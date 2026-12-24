module

public import CoreLean.WilsonLoop.Core.OneLoopWindow
public import CoreLean.WilsonLoop.Proof.Reduction
public import CoreLean.WilsonLoop.Proof.FlowData
public import CoreLean.WilsonLoop.Core.MovedPairAnalytic
public import CoreLean.WilsonLoop.Core.StepMoveFieldLocality
public import CoreLean.WilsonLoop.Proof.ReferenceGas
public import CoreLean.WilsonLoop.Proof.StepFactor
public import CoreLean.WilsonLoop.Proof.FlatHolonomy
public import CoreLean.WilsonLoop.Proof.StoppingEstimates
public import CoreLean.WilsonLoop.Proof.PhysicalQuotient

@[expose] public section

/-!
# The RG construction of [WL] and its results

This file holds the statement about the construction which remains to be proved for [WL]
Theorem 1.5 and its Nonvanishing proposition,
`CoreLean.WilsonLoop.exists_flowData_stoppingEstimates_of_window`: the estimates at the stopping
step ([WL] §8, `CoreLean.WilsonLoop.RGConstruction.HasStoppingEstimates`) and the bounds on two runs
from which [WL] §11.2 proves the comparison of two cutoffs
(`CoreLean.WilsonLoop.RGConstruction.HasTwoRunBounds`), for an RG construction in which the step
coefficients enter through the step factors of [WL] `def:step-factor`
(`CoreLean.WilsonLoop.StepCoefficients`).  It derives from it
`CoreLean.WilsonLoop.exists_flowData_stepFactors_of_window`, with the uniform bound, the comparison
of two cutoffs and the nonvanishing in the place of the estimates, then the same statement for
arbitrary coefficients per traversal and per corner,
`CoreLean.WilsonLoop.exists_flowData_massCorner_of_window`, then with the one-loop window the RG
construction of `CoreLean.WilsonLoop.exists_flowData_stepCoefficients`, and from that the four
results of [WL] on which the two rest:

* the coupling flow, [WL] `thm:coupling-flow`.  It is **proved**
  (`CoreLean.WilsonLoop.FlowData.couplingFlow`) from the two results of [WL] Section 4 about the
  coefficients of the flow, `prop:coefficients` and `thm:one-loop-window`, which are fields of
  the structure `CoreLean.WilsonLoop.FlowData`;
* the uniform bound ([WL] `thm:uniform-bound`), the comparison of two cutoffs
  ([WL] `thm:cauchy`), and the nonvanishing ([WL] `prop:nonvanishing`), which follow from the
  conclusion of the remaining statement.

The coefficients `b_{k+1}` at zero coupling are the defined `CoreLean.WilsonLoop.zeroCouplingCoeff`
(`Core/ZeroCoupling.lean`), and their window ([WL] `thm:one-loop-window`) is the theorem
`CoreLean.WilsonLoop.exists_abs_sum_zeroCouplingCoeff_sub_le` about them
(`Core/OneLoopWindow.lean`), which gives the constant `C_W` with which the remaining statement is
applied.

`CoreLean.WilsonLoop.boundAndLimit` follows by
`CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of`.

## Why there is one remaining statement and not two

The remaining statement has two parts of different kinds: the existence of the constants and of
the coefficients of the flow with the properties of [WL] Section 4 (a `FlowData`), and the
existence of step coefficients for which the construction with the couplings of that flow has
the three results.  They cannot be two independent theorems.  The densities of the construction
of [WL] are not yet defined in Lean, so that a `FlowData` is not tied to them, and

* the first part alone has little content: for constant `b`, constant coefficients form a
  `FlowData`, and for the defined `b` it says that some coefficients are close to `b`;
* the second part for every `FlowData` is not what [WL] proves: its bare couplings are those
  of the flow of the coefficients of its own densities, and its results are about the lattice
  theory at these bare couplings;
* the second part for a `FlowData` chosen by `Classical.choice` from the first could never be
  proved.

The two parts therefore share the existential quantifier over the `FlowData`.

## Implementation notes: the target proof tree

In [WL] the statement `CoreLean.WilsonLoop.exists_flowData_stepFactors_of_window` is the end
of §3.2–§12; the part `CoreLean.WilsonLoop.exists_flowData_stoppingEstimates_of_window` which
remains is the end of §3.2–§11, for the construction of `def:construction`.  The proof goes
through the following results, in this order.  Each becomes a named theorem about the defined
construction once the objects it speaks of are defined; the Lean which exists for it is named (in
`WilsonLoop/Core`, `WilsonLoop/Proof`, `WilsonLoop/Cluster`).

1. *The definitions*; no node below can be stated faithfully before them.
   * The densities `ϱ^h_n` of a history `h` of the tube (`def:construction`, `eq:history-factor`:
     `ϱ^h_{j+1} = 𝐑 F_{j+1} T ϱ^h_j` on the tori of `𝔗_∞`).  Lean: the class `Density`,
     `Density.IsDensity`; `ϱ₀` (`Density.initial`, `Density.isDensity_initial`); the operation `𝐑`
     (`Density.rOperation`, `Density.rOperationDensity`; Core `lem:r-integrals` at a term,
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
     `StepReferenceGases.lineCoefficient_spec` and `StepReferenceGases.cornerCoefficient_spec`
     (`lem:coefficients`(i), (ii)).  Not yet defined: the groups of the step and their values
     `c_𝒢` at the reference data (`def:groups-of-step`, `def:dressed-loop`(iii)).
2. `thm:densities` (Core `thm:inductive`), through `prop:construction-admissible`: the densities of
   every history are densities of the order `n` of the Core.  Lean: nothing beyond item 1.
3. `lem:infinite-volume` and `prop:coefficients`: the limits `β`, `β^c` exist and do not depend on
   the torus, `|β + β^c - b| ≤ δ'`, and `β + β^c` is continuous on `H_k`.  These are the fields
   `FlowData.abs_β_sub_le` and `FlowData.continuousOn_β`, so that the `FlowData` of the statement
   becomes a definition; with `thm:one-loop-window` they give the coupling flow
   (`FlowData.couplingFlow`, proved).  For the first family, (i) is Core `thm:fluctuation-integral`
   with Core `prop:polarisation`(i).  Lean: `FluctuationData`, the Mayer expansion and the
   activities `𝖧(Z)` (`Core/FluctuationActivities.lean`, `Core/ConditionedActivities.lean`),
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
   combination of the term expectations, `TermExpansion.hasSum_weight_smul_expect`.  With the
   estimates of item 7 and of `eq:nonvanishing-quantities` it is the field
   `RGConstruction.StoppingEstimates.exists_stoppingCombination` of the remaining statement.
7. `thm:uniform-bound` with `eq:remainder-bound`, from `cor:background-stopping`, `lem:term-bound`
   and `prop:large-field-weight`.  Lean: its last step, `eq:uniform-bound-split`, is
   `TermExpansion.norm_tsum_weight_smul_le` (from `norm_tsum_weights_le`), and the theorem from the
   estimates of the stopping step is `RGConstruction.HasStoppingEstimates.uniformBound`
   (**proved**); the conclusion is `RGConstruction.UniformBound`.
8. `thm:cauchy` (`RGConstruction.CutoffComparison`; in the remaining statement, the bounds on two
   runs `RGConstruction.HasTwoRunBounds` from which it follows), by two runs on common lattices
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
   `eq:constant-swap`.  Lean: the last step, the physical quotient with `eq:constant-swap` and the
   summability of `eq:cauchy-sequence`, is `RGConstruction.HasTwoRunBounds.cutoffComparison`
   (**proved**), from the bounds on two runs `RGConstruction.HasTwoRunBounds` (`TwoRunBounds`,
   `PhysicalQuotient`, at the scales `ComparisonScales`), which are the conclusion of the remaining
   statement; none of the other nodes.
9. `prop:nonvanishing` (`Nonvanishing`), from items 5–7, `eq:remainder-bound` and
   `lem:flat-holonomy` (`LatticeBox.norm_character_hol_sub_one_le`, proved).  The proof from the
   estimates of the stopping step, with `eq:nonvanishing-lower` (`le_norm_tsum_weights`),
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
  step, from the bounds on two runs to `thm:cauchy`, is
  `RGConstruction.HasTwoRunBounds.cutoffComparison`; the other nodes give the fields of
  `TwoRunBounds`.
* **(N) The nonvanishing** ([WL] §12: `prop:nonvanishing`, from `thm:stopping-identity`,
  `eq:remainder-bound` and `lem:flat-holonomy`), on (U).
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The statement which remains to be proved.**  The statement
`exists_flowData_stepFactors_of_window` with, in the place of the uniform bound ([WL]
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
`exists_flowData_stepFactors_of_window`; what that statement says and does not say about the
data of the construction holds here too.

The proof goes through [WL] §3.2–§11; its target proof tree is in the module docstring,
"Implementation notes: the target proof tree". -/
theorem exists_flowData_stoppingEstimates_of_window (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      ∃ F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P), F.CW = CW ∧
        ∃ c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool),
          (F.rgConstructionOfSteps G c).HasStoppingEstimates Λstar ∧
          (F.rgConstructionOfSteps G c).HasTwoRunBounds Λstar := by
  -- Proved infrastructure built for this statement, recorded here so that the dependency graph
  -- shows it until the steps that use it are stated (the items refer to the target proof tree of
  -- the module docstring).
  -- Item 4: the expansion of the words of the dressed loop at the step ([WL] `lem:word-expansion`,
  -- with covariant insertions analytic along the moved pairs) and the locality of the field
  -- `B'(A)` of a fluctuation ([WL] `sec:localisation-expansion`), inputs of `thm:inductive-step`.
  have _ :=
    @HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong.{0, 0}
  have _ := @HistoryTests.stepMoveField_apply_congr
  -- Item 1: the bound of the corner coefficient of a gas, from which `ζ` is formed ([WL]
  -- `lem:coefficients`(ii)); the line coefficients are recorded below.
  have _ := @ClusterGas.norm_cornerCoeff_le.{0, 0, 0, 0}
  -- Items 6 and 7: the expectation as a convex combination of term expectations
  -- ([WL] `thm:stopping-identity`), the field `StoppingEstimates.exists_stoppingCombination`,
  -- and the bound of that combination ([WL] `eq:uniform-bound-split`).
  have _ := @TermExpansion.hasSum_weight_smul_expect.{0, 0, 0, 0}
  have _ := @TermExpansion.norm_tsum_weight_smul_le.{0, 0, 0, 0}
  -- Item 9: the character of the holonomy of a nearly flat field ([WL] `lem:flat-holonomy`),
  -- the input of the lower bound of the term `ℓ₀` in
  -- `StoppingEstimates.exists_stoppingCombination`.
  have _ := @LatticeBox.norm_character_hol_sub_one_le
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
  -- The restatement through step coefficients does not narrow this leaf: every coefficient per
  -- traversal and per corner is one of step coefficients (`exists_flowData_massCorner_of_window`
  -- is the equivalent form for arbitrary coefficients).
  have _ := @FlowData.exists_rgConstructionOfSteps_eq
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
  sorry

/-- **The construction of [WL] and its three results.**  For `Λ_* ≥ 2` and every odd blocking
factor `L ≥ L₀(Λ_*) = max(2^52, 4 Λ_*² L₀^×)` ([WL] `eq:blocking-factor-condition`,
`blockingThreshold`), in the regime of the settings of the coefficients at zero coupling
(`ZeroCouplingSetting.regime`), for every number `C_W ≥ 0` of the one-loop window of the
coefficients `b_{k+1}` at zero coupling (`zeroCouplingCoeff`, [WL] `eq:beta-split`) there are

* a `FlowData` for the first coefficient `c = 11 κ / (48 π²)` of the `β`-function of `G`
  ([WL] `eq:one-loop-coefficient`, `GaugeGroup.oneLoopCoefficient`) and these `b`, with the
  window constant `C_W`: constants of the construction with the conditions of [WL] Sections 3
  and 4 (`ConstructionConstants`, in which `γ` is chosen after `C_W`, [WL] `eq:flow-gamma`) and the
  decrease `A = 2 c ln L` per step at zero coupling, and coefficients `β_{k+1} + β^c_{k+1}` on the
  histories of the tube of every target with the continuity and the bound `|β - b| ≤ δ'` of
  [WL] `prop:coefficients`;
* step coefficients `c K ḡ j χ` of every step `j` of the run at the cutoff `K` for the coupling
  `ḡ` and the character `χ` (`StepCoefficients`: the period `Π_j`, the coefficients `κ^{(j)}_v`
  and `ζ^{(j)}_{v,w}`, the indicator `𝟏_𝐑(j)` of an `𝐑`-step, and `μ^𝐑_{j,v}`, `ζ^𝐑_{j,v,w}`;
  [WL] `sec:coefficients`, `def:r-coefficients`)

such that the RG construction which they form through the step factors of [WL] `def:step-factor`
(`FlowData.rgConstructionOfSteps`: its normalisation is the product of the step factors
`exp log κ_j(C, χ)` of `eq:step-factor`,
`RGConstruction.HasStepCoefficients.normalisation_eq_prod_exp_logStepFactor`)
has the uniform bound ([WL] `thm:uniform-bound`),
the comparison of two cutoffs ([WL] `thm:cauchy`), and the nonvanishing
([WL] `prop:nonvanishing`).  In this RG construction the running couplings are *defined* from
the coefficients as in [WL] (`FlowData.runningCoupling`: the flow which starts at the smallest
bare coupling for which it ends at `ḡ`); they do not depend on the torus.  The stopping index and
the level threshold are those of [WL] `def:stopping-index` and `eq:level-threshold`, and the
constants of the window are `b = 2 c ln L - δ'`, `b' = 2 c ln L + δ'`
(`FlowData.hasOneLoopRate`).  The coupling flow [WL] `thm:coupling-flow` is not part of this
statement: it is proved for every `FlowData` in `FlowData.couplingFlow`.  The window itself is
the theorem `exists_abs_sum_zeroCouplingCoeff_sub_le` ([WL] `thm:one-loop-window`), about the
defined coefficients; `exists_flowData_stepCoefficients` combines the two.

**What is not tied to the construction of [WL].**  The coefficients `b` at zero coupling are those
of [WL] (`zeroCouplingCoeff`).  The other data are only asserted to exist: in [WL] `β K ḡ k` is
the sum of the coefficients in infinite volume (`eq:beta-definition`) of the two families of
regular terms which the step `k + 1` creates from the densities of a history of the tube of
`(K, ḡ)`, and the step coefficients are the coefficients of the line and bent-path gases of the
trivial term at the steps of the construction started at `g₀(K, ḡ)` (`def:step-factor`,
`def:r-coefficients`, `eq:line-coefficient`, `eq:corner-coefficient`;
`StepCoefficients.ofGases`), objects not yet defined in Lean.  `β` is tied
to `b` by `|β - b| ≤ δ'`, and `A = 2 c ln L` is pinned, so that the bare couplings run at the
rate of [WL], and the three results are about the expectations `𝔼_K` of the lattice theory at
these bare couplings.  The condition `bUpp_mul_sq_le_inv` of `ConstructionConstants` is not in
[WL]; it holds for `γ` small, as the other conditions on `γ` do.

**The step coefficients do not narrow the statement.**  They are free data, and the line
coefficients `κ^{(j)}_v` alone realise every coefficient per traversal
(`StepCoefficients.ofMassCorner`), so that this statement is equivalent to
`exists_flowData_massCorner_of_window`, the same statement for arbitrary coefficients `μ`
per traversal and `ζ` per corner (`FlowData.exists_rgConstructionOfSteps_eq`).  The form of
`def:step-factor` is the interface through which the defined coefficients will enter.

**How much the statement says while the step coefficients are existential.**  The three results
stand under one quantifier over the step coefficients, and the first two alone say little: the
uniform bound holds with the step coefficients `0`, for which the normalisation is `1` and
`|W_K(𝒞)| = |𝔼_K[W_𝒞]| ≤ 1`, and the uniform bound and the comparison of two cutoffs hold
together for step coefficients which make the normalisation of a loop of `P` bonds equal to
`e^{P L^{K-q} K}` (`CoreLean.WilsonLoop.boundOnly_trivial`).  The nonvanishing excludes such
coefficients only for the ensembles to which it applies: at couplings `ḡ ≤ ḡ₁`, ensembles of
admissible loops of small diameter with `∑ᵢ (P_q(Cᵢ)² + P(Cᵢ)/r(Cᵢ)) ≤ ℓ(c_𝒞, ḡ)`
(`eq:nonvanishing-length`).  `ḡ₁` and `ℓ` are existential, as in [WL] (`prop:nonvanishing`;
`eq:nonvanishing-function` sets `ℓ(c, ḡ) = 0` for `q < q_♯(c, ḡ)`), and they are chosen for
each level `q` and torus size `T/u`.  The step coefficients, which in [WL] too depend on the
character (through `π` in the insertions, `def:step-factor`), are free data here, and `ℓ` need
only tend to `∞` as `ḡ → 0`, so one may take `ℓ(c, ḡ) = 0` for `ḡ > h(c)`, with any decreasing
`h > 0`.  At a coupling `ḡ` the coefficients of every character `χ` with `h(c_χ) < ḡ` are then
unconstrained by the nonvanishing, and coefficients as above make the bound and the limit
trivial for every ensemble all of whose loops carry such characters.  The bound and the limit
therefore have content character by character, below a coupling threshold which depends on the
character (and on `q` and `T/u`), whereas in [WL] `thm:main` the coefficients of every
character are determined by the one construction, which gives the bound and the limit at every
`ḡ ∈ (0, γ₀]` and every level `q ≥ q_♯(c_𝒞, ḡ)`.  This difference disappears once the step
coefficients are defined from the construction (`StepCoefficients.ofGases` of the gases of the
trivial term); `ℓ` and `ḡ₁` need no change, since they are existential in [WL] too.

It follows from `exists_flowData_stoppingEstimates_of_window`, the estimates at the stopping step
from which [WL] §8 and §12 prove the uniform bound and the nonvanishing.  Its target proof tree is
in the module docstring, "Implementation notes: the target proof tree". -/
theorem exists_flowData_stepFactors_of_window (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      ∃ F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P), F.CW = CW ∧
        ∃ c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool),
          (F.rgConstructionOfSteps G c).UniformBound Λstar ∧
          (F.rgConstructionOfSteps G c).CutoffComparison Λstar ∧
          Nonvanishing (F.rgConstructionOfSteps G c) Λstar := by
  filter_upwards [exists_flowData_stoppingEstimates_of_window G hsimple Λstar L hΛ hOdd hL]
    with P hP CW hCW hW
  obtain ⟨F, hF, c, hS, hC⟩ := hP CW hCW hW
  exact ⟨F, hF, c, hS.uniformBound, hC.cutoffComparison, hS.nonvanishing⟩

/-- **The remaining statement for arbitrary coefficients per traversal and per corner**: the
statement `exists_flowData_stepFactors_of_window` with coefficients `μ` per traversal and `ζ` per
corner in the place of those of step coefficients (`StepCoefficients.stepMass`,
`StepCoefficients.stepCorner`, [WL] `eq:mass-and-corner`).  It follows from that statement with
`μ = stepMass` and `ζ = stepCorner`, and it is equivalent to it, since every `μ` and `ζ` are those
of step coefficients (`FlowData.exists_rgConstructionOfSteps_eq`). -/
theorem exists_flowData_massCorner_of_window (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      ∃ F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P), F.CW = CW ∧
        ∃ (μ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
          (ζ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ),
          (F.rgConstruction G μ ζ).UniformBound Λstar ∧
          (F.rgConstruction G μ ζ).CutoffComparison Λstar ∧
          Nonvanishing (F.rgConstruction G μ ζ) Λstar := by
  have := hsimple.neZero
  exact (exists_flowData_stepFactors_of_window G hsimple Λstar L hΛ hOdd hL).mono
    fun P h CW hCW hwin ↦
      let ⟨F, hF, c, hc⟩ := h CW hCW hwin
      ⟨F, hF, _, _, hc⟩

/-- **The RG construction with the coefficients at zero coupling of [WL]**: for `Λ_* ≥ 2` and
every odd `L ≥ L₀(Λ_*)`, at every setting of the coefficients at zero coupling in the regime
(`ZeroCouplingSetting.regime`: `a^v_1` small and `M = L^e` large, the regime of [WL]
`lem:zero-coupling-family` and `thm:one-loop-window`) there are a `FlowData` for the one-loop
coefficient of `G` and the coefficients `b = zeroCouplingCoeff P` of [WL] `eq:beta-split`, and
step coefficients, such that the RG construction has the uniform bound, the comparison of two
cutoffs, and the nonvanishing.  It follows from the one-loop window ([WL] `thm:one-loop-window`,
`exists_abs_sum_zeroCouplingCoeff_sub_le`), which gives `C_W` in the regime, and
`exists_flowData_massCorner_of_window`.  That `b` does not depend on the setting is
`eventuallyConst_zeroCouplingCoeff`, and that the regime has settings is
`ZeroCouplingSetting.regime_neBot`. -/
theorem exists_flowData_stepCoefficients (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∃ (F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P))
        (μ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
        (ζ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ),
        (F.rgConstruction G μ ζ).UniformBound Λstar ∧
        (F.rgConstruction G μ ζ).CutoffComparison Λstar ∧
        Nonvanishing (F.rgConstruction G μ ζ) Λstar := by
  have := hsimple.neZero
  exact ((exists_abs_sum_zeroCouplingCoeff_sub_le hsimple).and
    (exists_flowData_massCorner_of_window G hsimple Λstar L hΛ hOdd hL)).mono
    fun P ⟨⟨CW, hCW, hwin⟩, h⟩ ↦
      let ⟨F, _, μ, ζ, hF⟩ := h CW hCW hwin
      ⟨F, μ, ζ, hF⟩

/-- The RG construction of [WL] with the four results from which Theorem 1.5 and the
Nonvanishing proposition follow, for every odd `L ≥ L₀(Λ_*)`.  The coupling flow, with the
one-loop coefficient of `G`, is the proved `FlowData.couplingFlow`; the other three are
`exists_flowData_stepCoefficients`, at a setting of the regime (`ZeroCouplingSetting.regime_neBot`).
-/
theorem exists_rgConstruction (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ rg : RGConstruction G L,
      rg.CouplingFlow G.oneLoopCoefficient ∧ rg.UniformBound Λstar ∧
        rg.CutoffComparison Λstar ∧ Nonvanishing rg Λstar := by
  have := hsimple.neZero
  have h49 : 49 ≤ L := by
    have : (49 : ℝ) ≤ L := le_trans (by norm_num) ((two_pow_le_blockingThreshold Λstar).trans hL)
    exact_mod_cast this
  have := ZeroCouplingSetting.regime_neBot G hOdd h49
  obtain ⟨_, F, μ, ζ, h⟩ :=
    (exists_flowData_stepCoefficients G hsimple Λstar L hΛ hOdd hL).exists
  exact ⟨F.rgConstruction G μ ζ, F.couplingFlow G μ ζ, h⟩

end WilsonLoop

end CoreLean
