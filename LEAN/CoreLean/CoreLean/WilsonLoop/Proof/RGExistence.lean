module

public import CoreLean.WilsonLoop.Core.StepBetaSetting
public import CoreLean.WilsonLoop.Proof.ComparableCoefficients
public import CoreLean.WilsonLoop.Proof.ConstantConditions
public import CoreLean.WilsonLoop.Proof.ConstantThresholds
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.CoreAttachments
public import CoreLean.WilsonLoop.Proof.CoreRun
public import CoreLean.WilsonLoop.Proof.CoreRunFirstFamilyTotal
import CoreLean.WilsonLoop.Proof.CornerMatch
import CoreLean.WilsonLoop.Proof.FlatSumJointLaw
import CoreLean.WilsonLoop.Proof.FlatSumWord
public import CoreLean.WilsonLoop.Proof.FrameChainSetting
public import CoreLean.WilsonLoop.Proof.HistoryStepWorlds
public import CoreLean.WilsonLoop.Proof.HistoryRunAgreement
public import CoreLean.WilsonLoop.Proof.HistoryStepLimit
public import CoreLean.WilsonLoop.Proof.FramePolarisation
public import CoreLean.WilsonLoop.Proof.HistoryCoeffContinuity
public import CoreLean.WilsonLoop.Proof.HistoryRunExtension
import CoreLean.WilsonLoop.Proof.HistoryRunMass
import CoreLean.WilsonLoop.Proof.InactiveOperationLaw
public import CoreLean.WilsonLoop.Proof.RunDensities
import CoreLean.WilsonLoop.Proof.StepFactorRecoveryInputs
import CoreLean.WilsonLoop.Proof.StepRegionLaw
import CoreLean.WilsonLoop.Proof.StepSettingIndependence
public import CoreLean.WilsonLoop.Proof.TestedOperationNumbers

/-!
# The existence of the construction of [WL], with the densities of the Core

This file holds the first of the three statements into which the RG induction of [WL] is divided
(`Proof/RGInduction.lean`):
`CoreLean.WilsonLoop.exists_isWLConstruction_hasDensities_of_window`, the existence of the
construction of [WL] (`RGConstruction.IsWLConstruction`, `def:construction`) whose densities are
those of the Core (`ZeroCouplingSetting.WLConstruction.HasDensities`: [WL] `thm:densities`(ii),
`prop:construction-admissible`, `lem:infinite-volume`(i); Core `thm:inductive`), for every small
bound `γ_♯` on the coupling of the stopping scale, with constants which satisfy the conditions of
[WL] `app:conditions` which are explicit (`WLConstantConditions`) and are beyond any given
threshold (`WLThresholds`).  The other two statements are the estimates of [WL] §5–§11 for every
such construction with constants beyond thresholds which they choose.

## Main statements

* `exists_isWLConstruction_hasDensities_of_window`: the statement, not yet proved; its proof
  records the proved infrastructure built for it.
* `exists_isWLConstruction_of_window`, `exists_isWLConstruction`: the existence of the construction
  alone, which follows.

## Implementation notes

* **What the statement holds.**  The Core's §12–§17 for the run of the construction (the step,
  the collected family, the `𝐑`-operation and the induction: `thm:step-density`,
  `thm:collected-step`, `thm:r-operation`, `thm:inductive`), [WL] §3–§4 (the construction is
  that of the Core, the coefficients in infinite volume, `prop:coefficients`; the coupling flow
  `thm:coupling-flow` is proved), and, since the recovery of the step factors is one of the
  defining identities (`RGConstruction.IsWLConstruction.hasRunRecoveredStepFactorsAt`,
  [WL] `eq:recover-step`), the part of [WL] §6–§7 from which `eq:recover-step` is derived
  (`thm:flat-part`, `prop:r-flat-part`, `lem:coefficients`).
* **The conditions on the constants.**  The constants which the statement chooses satisfy
  `WLConstantConditions`, the conditions of [WL] `app:conditions` and Core `sec:constants` which
  are explicit in them, and are beyond the given threshold, which stands for the lower bounds of
  the estimates by numbers not yet defined ([WL] `app:constants`: each constant is chosen beyond
  the conditions of its stage); the estimates assume both.  The statement chooses `T` before
  the constants `K` (among them the rate `κ`), where [WL] chooses `κ` at stage 3 and the
  constants of the terms at stage 4: all of them are existential, and no constant of the stages
  0 to 5 depends on `C_W`, so the order of the quantifiers does not constrain the choice.
* **Every small bound `γ_♯`.**  [WL] takes for `γ_♯` the least of the requirements on the
  representations (`sec:cauchy-proof`), which belong to the estimates.  The construction exists
  for every bound below the one its own requirements give
  (`ZeroCouplingSetting.ExistsWLConstructionBelow`), so that the estimates can ask for a smaller
  one (`ZeroCouplingSetting.ExistsWLConstructionBelow.and_of_forall`).

## References

* [WL] `def:construction`, `thm:densities`, `prop:construction-admissible`, `eq:beta-definition`,
  `lem:infinite-volume`, `prop:coefficients`, `thm:coupling-flow`, `def:step-factor`,
  `eq:recover-step`, `app:constants`.
* Core `thm:inductive`, `thm:step-density`, `thm:collected-step`, `thm:r-operation`.
-/

@[expose] public section

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The construction of [WL] exists, with the densities of the Core, for every small bound `γ_♯`**
([WL] `def:construction`, `thm:densities`, `prop:construction-admissible`, `lem:infinite-volume`,
`prop:coefficients`, `eq:recover-step`; Core `thm:inductive`).  For a simple group, every `Λ_* ≥ 2`
and every odd `L ≥ L₀(Λ_*)` there is beyond every bound `K₀` a factor `K_m ≥ 1` of the second
threshold (Core `def:step-regions`(vi)) such that, for every threshold `Θ` on the constants
(`WLThresholds`), a function of the log radius and the numbers of `thm:minimiser`, at the settings
`P` of the construction (`ZeroCouplingSetting.wlRegime`) there are constants `T` of the terms
(`TermConstants`, [WL] `app:constants`, stage 4) such that for every `C_W ≥ 0` of the one-loop
window of the coefficients at zero coupling of `P` there are constants `K` of the construction (the
rate `κ`, the number `b̄`, the number `C_* M⁶ C₉` of the coefficients with a reference length, the
numbers of the collection), a constant `a_⋆ > 0` of the operations (Core `eq:a-star`), the
numbers `s`, `M₀ > 0` of the box (Core `sec:constants`), the factors `f_R`, `f`, `c` of the radii,
the numbers `p.core` for Core `thm:inductive` and one choice of `C` with this `C_W` and the
stage 0 inequalities, of `M_c`, `O`, the numbers `Hc` of Core
`prop:history-regular`(ii) and of a bound `γ_♯⁰`, which with `T` and `K` satisfy the conditions of
[WL] `app:conditions` (`WLConstantConditions`) and are beyond the threshold of `P`
(`WLThresholds.Admits`), and with which, for every bound `γ_♯ ≤ γ_♯⁰` and every small `γ > 0`,
there is a construction of [WL] with these constants and the bound `γ_♯` (coefficients `β^c` of the
second family, run data `𝔇` of the tubes and an RG construction of [WL] with these data,
`RGConstruction.IsWLConstruction`, `ZeroCouplingSetting.ExistsWLConstructionBelow`) whose densities
are those of the Core at `K` and `p.core` (`ZeroCouplingSetting.WLConstruction.HasDensities`): on
every torus which admits the steps every history of the tube of a target has a run of Core
`thm:inductive` with these numbers and the laws, with the pending family, of the construction's run,
and the
coefficients `β_{k+1}`, `β^c_{k+1}` of the construction are coefficients of its families with the
reference length of half the side.  The run data of these constructions have the numbers `K_m`,
`a_⋆`, `s`, `M₀`, `f_R` and the collection, rotation and boundary radii at the reference couplings
on every tube setting (`ZeroCouplingSetting.WLConstruction.HasFixedRunNumbers`,
[WL] `lem:shared-parameters`, Core `lem:collection-depth`, `thm:step-density`).

The coefficients `β^c` of these constructions at adjacent cutoffs are close, with constants `cβ`
chosen with `K` and `p`, before `γ_♯` and `γ`
(`ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`; Supplement `eq:affine-two-runs`,
`lem:young-constants`). The estimates on two runs assume this clause of the construction. The source
proves it, in the induction which compares the two runs (Supplement `prop:two-run-step`), for the
families which the Core determines; the densities and the fixed numbers alone do not give it
(`exists_alternate`). So this clause waits for the same interfaces as the two-run induction (issue
#112, items 1–3: one construction witness, one step constant with prescribed `β` and `β^c`, the
operation along the run). With the densities and the fixed numbers it is the premise
`ZeroCouplingSetting.WLConstruction.HasTwoRunPremise` of the estimates on two runs.

The Core's `K_m` is the least number with the lower bounds of its estimates, and it depends on `L`
and `G` only.  A larger one serves as well: it makes `c_f` (Core `eq:step-component-factor`) and `γ`
smaller.  Here `K_m` comes before `Θ`, so that the threshold of an estimate may depend on it, and
`K₀` is the bound of the estimates (`ForallFixedNumbersBeyond`).  The remaining fixed numbers
are existential beside `K`, jointly with the subsequent choice of constants and before `γ`.
The sources choose `a_⋆`, `s` and `M₀` after the block size (Core `sec:labels`).

It is the first of the three statements of the RG induction (`Proof/RGInduction.lean`); the
estimates of [WL] §5–§11 are the other two, for every construction with the densities of the Core.
What it holds is listed in the module docstring.  The existence alone is
`exists_isWLConstruction_of_window`.

The threshold comes before the setting: [WL] chooses each constant beyond the lower bounds of the
estimates, in terms of the earlier stages (`app:constants`), and in Lean the block size is a number
of `P`, large in `wlRegime` in terms of the log radius and the numbers of `thm:minimiser`.  That
the choice is possible beyond every threshold, together with `e^{-2κ} S' ≤ 1/2`
(`WLConstantConditions.exp_mul_twoRunSum_le`), rests on the polynomial growth of the threshold of
the block size (`WLThresholds.exists_m_le`; [WL] `app:conditions`, stage 3) and on the exponential
decay of the threshold of the radii of the regular terms (`WLThresholds.exists_ᾱ_le`): for fixed
numbers the radii of Core `thm:small-field-step` decrease as a power of the block size only
(`SmallFieldStepNumbers.div_pow_le_ᾱ₀`), so they are beyond the threshold for large block sizes
(`WLThresholds.exists_forall_ᾱ_le`) and the number `N_t` of the recursion of two runs grows
linearly in the exponent of the block size
(`SmallFieldStepNumbers.IsValues.twoRunDepth_le`).  The constants `T` of the terms are the
values of that theorem (`WLConstantConditions.exists_isSmallFieldStepValues`), with the numbers
which the Core gives and a number `γ_κ ≤ 1` of the local domains.  These numbers depend on the
rate `κ`, through `γ_κ ≤ c_rl e^{-2¹⁷ κ}`, and the rate grows with the block size
(`e^{-2κ} S' ≤ 1/2` with `N_t ≥ 6 m`), so the two lemmas for fixed numbers do not give the choice
by themselves: it needs the lower bound `ᾱ₀ ≥ c M⁻⁶` with `c ≥ c' e^{-C κ}`, uniformly in `κ`.
The values at the steps of the chain come from `ZeroCouplingSetting.exists_levelStepNumbers`,
which fixes the rate before the setting.  The Core's proof bounds the threshold of the block size
by `C (1 + κ + log B_r + log γ_κ⁻¹)` (`thm:small-field-step`, the number `M''(κ, B_r)`;
`thm:fluctuation-integral`, `M'(κ)`; `eq:block-size`), while the statement of the theorem, the
Core's as upstream's, gives it existentially (upstream issue MathePhysics#69); with that bound the
threshold is
`L^e ≥ C (1 + κ + log B_r + log⁺ c⁻¹)` (`ZeroCouplingSetting.exists_levelStepNumbers_threshold`,
from upstream's `WalkFamilies.small_field_step_linear`).

The settings are those of `wlRegime`, not of `ZeroCouplingSetting.regime`: the construction forces
the layer condition `L³ (R₂ + 1) M₁ ≤ M` on `P` (`RGConstruction.IsWLConstruction.layerCondition`),
which fails at some setting of every set of `regime`
(`ZeroCouplingSetting.frequently_not_layerCondition_regime`).  The proof is to exhibit the
construction as `FlowData.isWLConstruction_rgConstructionOfSteps`: a `FlowData` whose coefficients
are `β_{k+1} + β^c_{k+1}` ([WL] `prop:coefficients` for them: continuity on the histories and
`|β_{k+1} + β^c_{k+1} - b_{k+1}| ≤ δ'`), run data of the construction
(`PreCouplingConstants.eventually_exists_isWLRun`, for every small `γ` and the constants chosen
before it by `ZeroCouplingSetting.eventually_exists_fitsStepConstants`, which have to satisfy
`0 < p₀`, `Mmin b ≤ L ^ m`, the thresholds of the stage room (`HasStageRoomThresholds`, from
`MinimiserConstants.eventually_hasStageRoomThresholds`) and `𝔤 ≠ 0` (`IsSimple.nontrivial_lieSpace`) as well; their numbers `M_c` and `Q.O` on all the tube settings,
chosen before `γ`, are those of `ExistsWLConstructionBelow`, with the rate of `Q.O` at most the
rate `δ₂` of `thm:background-field`, which is chosen after the numbers of `thm:minimiser` of `P`
(`ZeroCouplingSetting.exists_eventually_of_orbitRegime_exists_mem`); the numbers `Hc`
of `prop:history-regular`(ii) are chosen after them, `P` being in `wlRegime` and `M_c` large, and
the run data have the hypotheses of the part (ii) for small `γ`,
`PreCouplingConstants.eventually_hasPlaquetteHistories`), and step coefficients with which the
ratios of the words of the runs factorise ([WL] `thm:flat-part`, `prop:r-flat-part`,
`lem:coefficients`).  The densities are those of a run of Core `thm:inductive`
(`ParameterConstants.TubeSetting.IsHistoryCoreRun.isDensity`), with the second coefficients of
[WL] `eq:beta-definition` in the place of those read off the families of one torus.

**What the densities need.**  For every history the densities are those of a Core run with the
numbers `p.core` and the joint laws of the construction's run (`TubeSetting.historyDensity`), which
is used for its measures only.  A proof needs
* the run of Core `thm:inductive` at `p.core`, for every history and every torus which admits the
  steps, with step constants uniform in both;
* the agreement of the couplings, and of the regular families and coefficients at the lower scales,
  of the densities of two successive orders
  (`ParameterConstants.TubeSetting.IsHistoryCoreRun.couplings_eqUpTo`; Core
  `thm:step-density`(ii)), which `StepFrame.IsStepOf` does not record;
* the numbers form of the density of every order
  (`ParameterConstants.TubeSetting.IsHistoryCoreRun.hasNumbersForm`; Core `lem:numbers-form`),
  which `StepFrame.Run` does not record.  The run is to be the one which the Core constructs, with
  its choice of the constants of the terms: a run with the same densities can have other constants.
  At order zero it is proved (`HistoryRun.hasNumbersForm_zero`);
* the agreement of the spaces of pairs of the frame with those over the reference sequence of each
  step (`ParameterConstants.TubeSetting.IsHistoryCoreRun.seqAgree`; Core `def:pair-space`), which
  the frames of Core `thm:step-density` have
  (`ParameterConstants.TubeSetting.IsHistoryFrames.seqAgree`);
* the first two collection radii of the frame, `α₀ / f` and `α₁ / f`, at every scale up to the last
  (`ParameterConstants.TubeSetting.IsHistoryCoreRun.collectionRadii_eq`; Core
  `lem:collection-depth`).  The frames of the Core have them by their construction, but the
  statements about these frames give it only below the last scale, with a number `f` which may
  depend on the step (`RegionNums.IsGood.coll₀`, `RegionNums.IsGood.coll₁`; issue #112);
* the radii of the pairs of the constructions
  (`ParameterConstants.TubeSetting.IsHistoryCoreRun.hasOperationRadii`; Core
  `def:evaluation-pairs`, `thm:step-density`), which the frames of `exists_stepWorld_tori_radii`
  have.  The numbers `p.core.radii` of both are chosen before `γ`;
* the equality of the laws of the two runs, with the pending family, at positive order, which is
  assumed in the field `ParameterConstants.TubeSetting.IsHistoryCoreRun.hasPendingLaws` (expected
  from Core `thm:step-density`, `thm:r-operation`(i), (v), `eq:r-exponentiation`; issue #112, items
  8 and 9).  At order zero it is proved (`HistoryRun.IsWL.hasPendingLaws_of_k_eq_zero`).  At
  positive order `HistoryRun.IsWL.hasRetainedLaws` proves the weaker equality without the pending
  family, if the run has the identities of the step and of the operation for functions of the
  retained state (`HistoryRun.HasRetainedIdentities`) and the operation drops no term of the
  history. -/
theorem exists_isWLConstruction_hasDensities_of_window (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) (K₀ : ℝ≥0) :
    haveI := hsimple.neZero
    ∃ Km : ℝ≥0, K₀ ≤ Km ∧ ∀ Θ : (Σ r, MinimiserConstants G r L) → WLThresholds,
      ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∃ T : TermConstants, ∀ CW : ℝ, 0 ≤ CW →
        (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
          2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
        ∃ (K : DensityConstructionConstants) (p : FixedNumbers G L)
          (cβ : CoefficientComparisonConstants T), p.Km = Km ∧
          P.ExistsWLConstructionBelow T CW (fun C eMc O _ ↦
              WLConstantConditions T C eMc O K ∧ (Θ ⟨P.r, P.K⟩).Admits C eMc O K)
            (·.HasTwoRunPremise K p cβ) := by
  -- The Core run of a history has the frame numbers and the reference coefficients below. The
  -- runs on all covers of a torus are still to be constructed.
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.isAdmissible
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.le_refLength_mul
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.isRefCoeff
  -- For [WL] `lem:infinite-volume`(ii), compare compatible choices on the covers at every order.
  have _ := @ParameterConstants.TubeSetting.HistoryRun.agree_and_freshAgree
  -- Package the completed induction on each torus with the prescribed coefficients.
  have _ := @ParameterConstants.TubeSetting.HistoryRun.isWL_ofRun
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.totalMass_eq_initial_of_isFlow
  -- The frames of a history on all larger tori: the input to the induction on the step which
  -- constructs the runs. The numbers of the minimiser, `M_c`, `κ`, `κ₀`, `c_A`, `E^c_0`, `c_θ`,
  -- `c_h` and `γ₅` are uniform in the tube and the history; the step constants and the other
  -- numbers of the frames are chosen after the history (`MathePhysics/4D_Wilson_Loop_RG#95`).
  have _ := @exists_isHistoryFrames_tori
  -- Frames of a step with the radii at numbers chosen before `γ` (Core `def:evaluation-pairs`,
  -- `thm:step-density`), as the clause `hasOperationRadii` asks.
  have _ := @exists_stepWorld_tori_radii
  have _ := @ParameterConstants.TubeSetting.IsHistoryFrames.hasMinimalOrbit
  -- For [WL] `eq:two-integrals`, supply Core `lem:r-integrals` on the fresh densities
  -- of this run and use the flow equations for its own coefficients.
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.totalMass_eq_partitionFunction_of_isFlow
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.numerator_div_totalMass_of_isFlow
  -- The construction is to be exhibited in this form, with the run data of the construction.
  have _ := @FlowData.isWLConstruction_rgConstructionOfSteps
  have := hsimple.neZero
  have hL₂₈ : 28 ≤ L := by
    have h := (two_pow_le_blockingThreshold Λstar).trans hL
    exact_mod_cast (show (28 : ℝ) ≤ L by linarith)
  -- The rate `δ₂` of `thm:background-field` and a threshold `e₀` of the block size `M_c` are
  -- chosen after the numbers of `thm:minimiser` of `P`, as functions of them: beyond `e₀`, the
  -- numbers `Hc` of `prop:history-regular`(ii) exist for the numbers `Q` of a step whose rate is at
  -- most `δ₂` (`PreCouplingConstants.eventually_hasPlaquetteHistories`).
  obtain ⟨δe, hδe, hHc⟩ := ZeroCouplingSetting.exists_eventually_of_orbitRegime_exists_mem
    (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ) (Q := fun r hr K (δe : ℝ × ℕ) ↦ ∀ eMc ≥ δe.2,
      K.HasPlaquetteHistoryNumbers hr G.lieInput_of_compactSpace eMc δe.1)
    ⟨(1, 0), Set.mk_mem_prod (Set.mem_Ioi.2 one_pos) trivial⟩ fun _ hr ↦
      (PreCouplingConstants.eventually_hasPlaquetteHistories hr G.lieInput_of_compactSpace
        hL₂₈).mono fun _ ⟨δ, hδ, hK⟩ ↦
          let ⟨e, he⟩ := Filter.eventually_atTop.1 hK
          ⟨(δ, e), Set.mk_mem_prod hδ trivial, he⟩
  have _ := hHc
  -- The constants are chosen before `γ`, with `M_c ≥ e₀` and the numbers `Q` of a step below the
  -- rate `δ₂`, and the run data exist for every small `γ`.
  have _ := fun (f : (Σ r, MinimiserConstants G r L) → ℕ) f₂ f₃ ↦
    ZeroCouplingSetting.eventually_exists_fitsStepConstants G hsimple L (fun σ ↦ max (f σ) (δe σ).2)
      (fun σ ↦ (δe σ).1) (fun σ ↦ (hδe σ).1) f₂ f₃
  have _ := @PreCouplingConstants.eventually_exists_toParameterConstants
  -- The numbers of the box, those of `prop:history-regular` and the thresholds of the densities of
  -- the boxes exist beyond one function of the numbers of `thm:minimiser` of `P`, and the block
  -- size `M_c` of the first of these results is chosen beyond it.
  have _ := ZeroCouplingSetting.exists_eventually_runConstants G L
  have _ := @PreCouplingConstants.eventually_exists_isWLRun
  have _ := @MinimiserConstants.eventually_hasStageRoomThresholds
  -- Its run data have the numbers `K_m`, `a_⋆`, `s` and `M₀` fixed before `γ` (Core
  -- `def:step-regions`(vi), `eq:a-star`, `sec:constants`), if the numbers of the runs are chosen
  -- with this `K_m`: `s` and `M₀` are those of one choice of the numbers of the box.
  have _ := @RunData.HasRunNumbers.hasFixedNumbers
  -- Choose `p.runNumbers` for the upper history on each tube setting (Core `lem:collection-depth`,
  -- `thm:step-density`). The frames of other histories retain their own coupling-dependent radii.
  have _ := @RunData.HasRunNumbers.hasFixedRadii
  -- The numbers `Hc` of `prop:history-regular`(ii) are chosen after `M_c` and `O`, before `γ`, for
  -- `P.K` in the orbit regime and `M_c` large, and the run data have the hypotheses of the part
  -- (ii) with them for small `γ` (`WLConstruction.hasPlaquetteHistories`), from the choice of `δ₂`.
  -- At the pinned smallness `s = c₉ M^{-10}` of the run data of the construction, the box measures
  -- are Borel: the clause `isBoxWeightMeasurable` of the hypotheses of `lem:r-integrals`
  -- (`TubeSetting.HasRIntegralsSteps`, ledger #675).
  have _ := @RunData.HasCoreNumbers.isBoxWeightMeasurable
  -- The clause `𝒩^r_X ≠ 0` of the same hypotheses is `prop:box-denominator`, here with the density
  -- `eq:box-density` of the laws of the boxes, for the constants of the construction (ledger #818).
  have _ := @exists_box_density
  have _ := @ZeroCouplingSetting.exists_eventually_of_orbitRegime
  -- The condition `E^c_0 γ^{κ₀ - 4} ≤ E₀` of the constants of the terms holds for small `γ`.
  have _ := @TermConstants.eventually_Ec_le_E₀
  -- The constants `E₀`, `ᾱ₀`, `ᾱ₁` of the terms are the values of Core `thm:small-field-step`
  -- (`WLConstantConditions.exists_isSmallFieldStepValues`): the constants of the regular terms of
  -- the steps of the chain are such values, with upstream's numbers, for every rate fixed before
  -- the setting (`exists_levelStepNumbers`).  For fixed numbers the radii are beyond the threshold
  -- of the radii for large block sizes, and `N_t` grows linearly in the exponent of the block
  -- size; the numbers depend on `κ` through `γ_κ`, and `e^{-2κ} S' ≤ 1/2` needs these bounds
  -- uniformly in `κ`, with a threshold of the block size which grows polynomially in `κ`.
  have _ := @ZeroCouplingSetting.exists_levelStepNumbers
  -- The threshold of the block size grows linearly in `κ` (Core `thm:small-field-step`, the number
  -- `M''(κ, B_r)`), so the rate can be chosen after the block size, as [WL] chooses it.
  have _ := @ZeroCouplingSetting.exists_levelStepNumbers_threshold
  have _ := @SmallFieldStepNumbers.E₀_eq_stepE₀
  have _ := @SmallFieldStepNumbers.space_admissible
  have _ := @SmallFieldStepNumbers.five_mul_C₁₈_mul_ᾱ₀_le
  have _ := @SmallFieldStepNumbers.C₁₈_mul_ᾱ₁_le
  have _ := @SmallFieldStepNumbers.ᾱ₀_le_a₆
  have _ := @SmallFieldStepNumbers.cloc_le_csp
  have _ := @WLThresholds.exists_forall_ᾱ_le
  have _ := @SmallFieldStepNumbers.IsValues.twoRunDepth_le
  -- With numbers which are not tied to the Core the field is three relations of the constants.
  have _ := @TermConstants.exists_isSmallFieldStepValues_iff
  -- The coefficients are continuous on the histories (`IsWLConstruction`; `prop:coefficients`(ii),
  -- Core `prop:coupling-continuity` and `thm:small-field-step`(v)): the activities of a step are
  -- continuous in the parameter of its data, by `lem:activity-parameters`(ii), at the background
  -- and at the quadruples of the case (b), and with a mean.
  have _ := @IsActivitySetting.tendstoUniformlyOn_restrictParamTerm.{0, 0, 0, 0}
  have _ := @IsActivitySetting.continuousAt_activity_restrictParamTerm.{0, 0, 0, 0}
  have _ := @IsActivitySetting.continuousAt_activity_activityRestrict_restrictParamTerm.{0, 0, 0, 0}
  have _ := @IsActivitySetting.continuousAt_activity_paramTerm.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- The terms with any factor of the cut-offs are, too, by the last statement of
  -- `lem:activity-term`.
  have _ := @IsActivitySetting.tendstoUniformlyOn_factorParamTerm.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- The coefficient of the second family is continuous on the histories
  -- (`IsCollectedCoeff.continuousOn`, [WL] `prop:coefficients`(ii)), given the continuity of the
  -- first summand below, the continuity of the sums of the moments on the covers on the histories
  -- longer by one entry (Core `prop:coupling-continuity`) and their uniform convergence
  -- (`lem:infinite-volume`(iii)); these two are to come from the runs on the covers.
  have _ := @ParameterConstants.TubeSetting.continuousOn_secondCoeff_of_cover_of_lt
  have _ :=
    @ParameterConstants.TubeSetting.continuousOn_histories_of_norm_sub_le_refBound_cover_of_lt
  -- The first summand of `FlowData.continuousOn_β` in [WL] `prop:coefficients`(ii) is defined
  -- by `eq:beta-definition`, with `eq:beta-split` as its decomposition. Stage 0 gives `1/2 < p₀`.
  have _ := ((ZeroCouplingSetting.eventually_continuousOn_historyStepBeta hsimple).filter_mono
    (ZeroCouplingSetting.wlRegime_le_regime G L)).mono
      fun _ hβ (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero) ↦
        hβ C (lt_trans (by norm_num : (1 : ℝ) / 2 < 37 / 2) hC.thirtySeven_div_two_lt_p₀)
  -- The densities of the Core run of a history are densities at every order (Core `thm:inductive`,
  -- [WL] `thm:densities`), from the step (`thm:step-density`) and the `𝐑`-operation
  -- (`thm:r-operation`), for run data in the setting of the construction and coefficients
  -- `β_{j+1}(h)` which are coefficients of the first families of the steps
  -- ([WL] `prop:coefficients`).
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.isDensity
  have _ := @ParameterConstants.TubeSetting.IsRunData.isConstructionSetting
  have _ := @ParameterConstants.RunFamily.HasTermBounds.isConstructionConstants
  have _ := @ZeroCouplingSetting.exists_hasFirstFamilyCoefficients_historyStepBeta
  have _ := @ParameterConstants.TubeSetting.HasFirstFamilyCoefficients.mono
  -- The coefficients of the first families of the Core's step (`step_density_tori`): a frame
  -- gives settings of the chain with its numbers of `thm:minimiser`, in the regime for a large
  -- block exponent, and the torus of the frame is a torus of the chain.
  have _ := @ZeroCouplingSetting.eventually_ofFrame
  -- Use the common cut-off threshold to identify the frame's first-family
  -- coefficients with those of the construction on each history ([WL] lem:infinite-volume(iv)).
  have _ := @ZeroCouplingSetting.exists_stepBeta_eq
  have _ := @ZeroCouplingSetting.historyStepBeta_eq_of_le
  -- At each order use the common constants of the step worlds to compare the first
  -- limit on the covers with the history coefficient, then use it on every cover.
  have _ := @ParameterConstants.TubeSetting.matchesStepMoment_ofFrame
  have _ := @ZeroCouplingSetting.exists_isCoefficient_historyStepBeta
  -- Read the prefactor as the normalisation of the level ([WL] `lem:zero-coupling-family`)
  -- and the old totals through old families on one torus (Core `def:old-terms`).
  have _ := @ZeroCouplingSetting.LevelPrefactor.prefactor_mul_gauss_eq
  have _ := @ZeroCouplingSetting.exists_levelPrefactor
  have _ := @ZeroCouplingSetting.eventually_ofReal_levelFluctIntegral_eq_of_isOldFamiliesOn
  -- Apply Core `eq:step-torus-identity` at regular minimal configurations and take the
  -- real part for the first family of `thm:step-density`(ii). The run supplies the step,
  -- the frame inequalities at its numbers and the old families on this torus.
  have _ := @StepFrame.IsFirstStepFamily.exists_hasLevelStepFamilies
  have _ := @TorusStep.HasLevelStepFamilies.regularity_pos
  have _ := @TorusStep.HasLevelStepFamilies.cutoff_pos
  have _ := @StepFrame.IsFirstStepFamily.torusTotal_eq
  have _ := @StepFrame.IsFirstStepFamily.familyCoeff_eq_stepCoeff
  have _ := @TorusStep.geo_S_eq_levelSeqDom
  have _ := @StepWorld.fortyNine_le_L
  -- [WL] `eq:beta-definition` along the covers of a torus: a coefficient of the families of every
  -- cover is their limit and is unique; for the first family, the limit of the coefficients of the
  -- step functionals.  Bounds on every cover pass to it: with the families of the second family
  -- of the steps, the bound `|β^c_{k+1}| ≤ C₉ C_δ E^c_{k+1}` of `IsCollectedCoeff.abs_le`.
  have _ := @ParameterConstants.TubeSetting.tendsto_familyCoeff_cover
  have _ := @ParameterConstants.TubeSetting.eq_of_isRefCoeff_cover
  have _ := @ParameterConstants.TubeSetting.abs_le_of_isRefCoeff_cover_of_isPolarisationConstants
  have _ := @ParameterConstants.TubeSetting.HasFirstFamilyCoefficients.eq_of_cover
  -- The coefficients of families of the covers given by regular terms which agree on the small
  -- domains converge, and the limit is a coefficient of every cover (Core
  -- `cor:infinite-volume-coefficient`, [WL] `lem:infinite-volume`(iii); in the regime, with no
  -- condition on the block size); the totals of both families of a step are real up to constants,
  -- as it asks.
  have _ := @ZeroCouplingSetting.eventually_exists_familyCoeff_isRefCoeff_cover
  have _ := @Density.IsStepFamilies.exists_familyTotal_second_eq
  -- For the first family of the torus step, use the real trace moments in the reference
  -- charts, then return the limit to the frame at the same constants and length.
  have _ := @DensityConstants.im_familyCoeff_realPart
  have _ := @TorusStep.im_familyCoeff_E
  have _ := @StepFrame.HasStepWith.exists_isCoefficient_first
  have _ := @StepFrame.IsCoefficient.exists_isPolarisationCoeff
  have _ := @StepWorld.familyCoeff_eq_ofReal_natCast_mul_re_polBeta
  have _ := @StepFrame.isCoefficient_mul_of_isRefCoefficient
  -- A completed induction with the prescribed coefficients is the run which `HasDensities` asks
  -- for, given the laws with the pending family; at order zero these are proved. The flow has the
  -- sum of the two coefficients, and on the covers of a torus the second coefficients are the
  -- limits of those of the second families.
  have _ := @ParameterConstants.TubeSetting.isHistoryCoreRun_ofRun
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.hasPendingLaws_of_k_eq_zero
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.hasJointLaws_of_k_eq_zero
  -- The numbers form of its densities (Core `lem:numbers-form`) starts at the bare density.
  have _ := @ParameterConstants.TubeSetting.HistoryRun.hasNumbersForm_zero
  have _ := @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isCoreRun_cover
  have _ := @ZeroCouplingSetting.WLConstruction.HasDensities.tendsto_familyCoeff_βc
  have _ := @ZeroCouplingSetting.WLConstruction.flowCoeff_eq_add
  -- A smaller bound `γ_♯` gives a larger level threshold, so the recovery of the step factors is
  -- asked at fewer levels: the construction exists for every bound below one.
  have _ := @ConstructionConstants.antitone_qsharp_toParameters
  -- Proved infrastructure built for this statement, recorded here so that the dependency graph
  -- shows it until the steps that use it are stated (the items refer to the target proof tree of
  -- `Proof/Construction.lean`).
  -- (β) prop:construction-admissible: the cubes, thresholds, radii and depth of a tube form an
  -- admissible system of the Core for every history, the system on which the densities `ϱ^h_n` of
  -- def:construction (`Density.step`, the `𝐑`-operation, the history densities) are to be built.
  have _ := @ParameterConstants.TubeSetting.isAdmissible_parameterSystem
  have _ := @ParameterConstants.TubeSetting.depth_cubeSystem
  have _ := @Tube.IsHistory.abs_sub_le
  -- Item 1: the bound of the corner coefficient of a gas, from which `ζ` is formed ([WL]
  -- `lem:coefficients`(ii)); the line coefficients are recorded below.
  have _ := @ClusterGas.norm_cornerCoeff_le.{0, 0, 0, 0}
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
  have _ := @FlowData.hasRunRecoveredStepFactorsAt_rgConstructionOfSteps
  -- Proved inputs towards eq:recover-step (a field of `IsWLConstruction`, still open for the run).
  have _ := @ParameterConstants.TubeSetting.stepFactorRecoveryInputs
  -- The words are quotients by the positive value N_n[1](1; ℓ₀) (eq:flat-value-ratio). A run of
  -- the construction has it at a history with a run of the Core: by their joint laws, and as
  -- the spaces of pairs of the run agree with those of each step, the density of the part with
  -- the label of ℓ₀ is continuous at the trivial field (S-prop:flat-values).
  have _ := fun (PC : ParameterConstants L) (𝔇 : PC.RunFamily G) (P : ZeroCouplingSetting G L)
      (H : 𝔇.IsWLRun P) (S : PC.TubeSetting) (hS : S.Admits) (K : DensityConstructionConstants)
      (F : CoreRunNumbers G L) (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
      (hx : S.tube.IsHistory S.K S.k x) (R : S.HistoryRun G)
      (h : S.IsHistoryCoreRun (𝔇.runData S) K F β₁ βc x R) (n : ℕ) (hn : n ≤ S.k) ↦
    have hnum := fun j (hj : j < n) ↦ H.isStepNumbers S x hx j (hj.trans_le hn)
    (h.hasContinuousFlatSum (𝔇.isRunData S) (H.isOperationNumbers S hS) hx hn
      hnum).exists_hasLabelValue_pos (𝔇.isRunData S) (H.isOperationNumbers S hS) hx hnum
  -- Several terms may carry the label of ℓ₀, so the word is the quotient of two sums of flat terms;
  -- it is `v 1` when the flat numerator is the flat sum times `v` (eq:flat-value-ratio).
  have _ := @ParameterConstants.TubeSetting.conditionalWord_eq_of_ae_eq_flatSum_mul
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
  have _ := @StepReferenceGases.cornerCoefficient_spec_of_rootMatch.{0, 0, 0, 0}
  -- lem:locality(i) on each torus, for the clusters with a short network, and eq:network-diameter
  -- for the others are to give the matches `hIn`, `hOut` of `cornerCoefficient_spec_of_rootMatch`
  -- through `nonempty_rootMatch_limitGas`; the condition of Kotecký and Preiss on each torus gives
  -- the root bounds through `rootBounded_of_KP`.
  have _ := @TorusGasSequence.nonempty_rootMatch_limitGas.{0, 0, 0, 0, 0, 0}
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
  -- the numbers of the steps of a run can satisfy the Core's hypotheses
  have _ := @RunData.exists_isStepNumbers
  -- For [WL] `thm:densities`, compare each region of Core `lem:step-term` at the same
  -- step setting before summing over the marks of `lem:step-gluing`. With the label's
  -- cut-off, the measures still agree after the factor of `thm:step-density`.
  have _ := @CoreTerm.integral_stepNewTerm
  have _ := @CoreTerm.label_stepNewTerm_eq
  have _ := @CoreTerm.blockBackground_stepNewTerm_eq
  have _ := @RegionPolymers.weighted_newTerm_eq
  -- For [WL] `thm:densities`, compare the raw and Core laws at fixed marks of `lem:step-gluing`
  -- before `thm:r-operation`. The auxiliary choices in `lem:step-term` may differ between runs.
  have _ := @CoreTerm.stepTermIntegrand_eq_of_ε_le
  have _ := @CoreTerm.stepTermIntegrand_eq_of_order_zero
  have _ := @CoreTerm.stepTermIntegrand_eq_of_oldTests
  have _ := @CoreTerm.stepTermIntegrand_eq_of_oldTests_of_ε_le
  have _ := @CoreTerm.stepTermIntegrand_eq_of_oldTests_of_order_zero
  have _ := @CoreTerm.newStepTerm_eq_of_historyNumbers_eq
  have _ := @CoreTerm.map_blockBackground_stepTerm_eq_of_largeComponents_eq_empty
  -- For [WL] `thm:densities`, compare the keys and joint laws after the fresh step.
  -- Through order three Core `thm:r-operation` admits the unchanged integrand.
  have _ := @OperationParams.not_isActive_of_le_three
  have _ := @MarkedDensity.sameJointLaw_cutOuter
  have _ := @ParameterConstants.TubeSetting.sameJointLaw_markedHistory_succ_of_not_isActive
  have _ := @StepFrame.IsOperationOf.exists_equiv_key_of_not_isActive
  have _ := @StepFrame.IsOperationOf.complexIntegral_eq_of_not_isActive
  have _ := @StepFrame.Run.exists_isOperationOf_sameJointLaw_of_not_isActive
  -- The results on the terms of the densities, the `𝐑`-operation, the components and the chain
  -- (Core `sec:step-density`, `sec:r-operation`) which no stated step uses yet are recorded in
  -- `Proof/CoreAttachments.lean`.
  have _ := coreAttachments
  sorry

/-- **The construction of [WL] exists, for every constant of the one-loop window**
(`def:construction`): for a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at the
settings `P` of the construction (`ZeroCouplingSetting.wlRegime`: the numbers of `thm:minimiser` of
`P` beyond thresholds and the block size large after them, [WL] Appendix A) and for every
`C_W ≥ 0` with which the coefficients at zero coupling of `P` have the one-loop window
(`thm:one-loop-window`), there is one choice of `C` with this `C_W` and the stage 0 inequalities,
of `M_c`, `O` and the numbers `Hc` of Core `prop:history-regular`(ii), and of a bound `γ_♯`, for
all small `γ` ([WL] `app:constants`, stages 0, 3 and 6).
The constants `T` of the terms are fixed before `C_W` at stage 4. For every small `γ` there are
coefficients `β^c` of the second family, run data `𝔇` of the tubes and an RG construction of [WL]
with these data (`RGConstruction.IsWLConstruction`,
`ZeroCouplingSetting.ExistsWLConstruction` with no further property).

It is `exists_isWLConstruction_hasDensities_of_window` at the threshold without conditions, without
the densities, at the largest of its bounds `γ_♯`
(`ZeroCouplingSetting.ExistsWLConstructionBelow.existsWLConstruction`). -/
theorem exists_isWLConstruction_of_window (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∃ T : TermConstants, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      P.ExistsWLConstruction T CW fun _ ↦ True := by
  have := hsimple.neZero
  obtain ⟨Km, -, hKm⟩ :=
    exists_isWLConstruction_hasDensities_of_window G hsimple Λstar L hΛ hOdd hL 0
  filter_upwards [hKm fun _ ↦ default] with P ⟨T, h⟩
  refine ⟨T, fun CW hCW hwin ↦ ?_⟩
  obtain ⟨K, _, _, -, hK⟩ := h CW hCW hwin
  exact hK.existsWLConstruction.mono fun _ _ ↦ trivial

/-- **The construction of [WL] exists** (`def:construction`): for a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at every setting `P` of the construction
(`ZeroCouplingSetting.wlRegime`) there are constants `T` of the terms and `PC` of the
construction, coefficients `β^c` of the second family, run data `𝔇` of the tubes and an RG
construction which is the construction of [WL] with these data.  The constant `C_W` of `PC` is
one of the one-loop window of `P` (`IsWLConstruction.oneLoopWindow`), which exists in the regime
([WL] `thm:one-loop-window`, `exists_abs_sum_zeroCouplingCoeff_sub_le`).  There are such settings
(`ZeroCouplingSetting.wlRegime_neBot`). -/
theorem exists_isWLConstruction (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L,
      ∃ (T : TermConstants) (PC : ParameterConstants L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ)
        (𝔇 : PC.RunFamily G) (rg : RGConstruction G L), rg.IsWLConstruction PC T P βc 𝔇 := by
  have := hsimple.neZero
  filter_upwards [(exists_abs_sum_zeroCouplingCoeff_sub_le hsimple).filter_mono
      (ZeroCouplingSetting.wlRegime_le_regime G L),
    exists_isWLConstruction_of_window G hsimple Λstar L hΛ hOdd hL] with P ⟨CW, hCW, hwin⟩ ⟨T, h⟩
  obtain ⟨w, -⟩ := (h CW hCW hwin).exists_wlConstruction
  exact ⟨T, w.PC, w.βc, w.runFamily, w.rg, w.isWLConstruction⟩

end WilsonLoop

end CoreLean
