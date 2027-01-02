module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.LargeFieldMassBound
import CoreLean.WilsonLoop.Proof.HistoryBoundaryCost
import CoreLean.WilsonLoop.Proof.HistoryChainWeight
import CoreLean.WilsonLoop.Proof.HistoryReduction
import CoreLean.WilsonLoop.Proof.InnerRegularLayers
import CoreLean.WilsonLoop.Proof.LabelMassFibres
import CoreLean.WilsonLoop.Proof.LayerComponentCost
import CoreLean.WilsonLoop.Proof.OperationLabelMass
import CoreLean.WilsonLoop.Proof.RGExistence
import CoreLean.WilsonLoop.Proof.RegularValues
import CoreLean.WilsonLoop.Proof.StoppingTermEstimates
import CoreLean.WilsonLoop.Proof.TrivialPairNumbers

/-!
# The large-field masses from a summed run — [WL] `sec:large-field-weight`

The proof of [WL] `prop:large-field-weight` uses the densities of the Core, in which the
operation sums the first-class choices (Core `thm:r-operation`).  The density `historyDensity` of
a run keeps these choices as separate terms.  The bounds of the masses speak only of the total
mass at each label, so they pass from one density to the other when these totals agree.

This file names the run that is needed, a *summed run*: a run of the construction on the same
history, with the estimates quoted in [WL], whose last density has the label masses of
`historyDensity`.  The bounds of the masses are proved from such runs.  Their existence is stated
and not proved.

## Main definitions

* `SummedRunConstants`: the constants of the estimates on the summed runs of a construction.
* `ParameterConstants.TubeSetting.HistoryRun.HasMassInputs`: the estimates on one run that enter
  the proof of `prop:large-field-weight`.
* `ZeroCouplingSetting.WLConstruction.HasSummedRuns`: every stopping run has a summed run.

## Main statements

* `exists_hasLargeFieldMassBound_of_hasSummedRuns`: summed runs give the bounds of the masses.
* `ZeroCouplingSetting.ForallWLConstructionsBelow.exists_hasLargeFieldMassBound`: the same for all
  constructions with given constants and a given property, at small couplings.
* `exists_eventually_hasSummedRuns_of_hasDensities`: the constructions with the densities of the
  Core have summed runs.  Not proved.

## Implementation notes

* The equality of the label masses is asked of *some* run.  It is not a consequence of
  `HistoryRun.IsWL`: the relation of a step to the old density (`StepFrame.IsStepOf`) fixes the
  integrals of the new terms summed over the regions of one old term, not the mass at one label.
* The normalisation of the bounds is `e^{-E^{ℓ₀}}` for the small-field term of the summed run, as
  in [WL].  The pure history of `historyDensity` has in general another constant.

## References

* [WL] `prop:large-field-weight`, `eq:term-majorant`, `eq:history-payment`,
  `eq:trivial-term-lower`, `eq:constant-difference`; Core `thm:r-operation`, `lem:numbers-form`,
  `eq:theorem-two`, `prop:summed-factors`.
-/

@[expose] public section

open scoped NNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- **The constants of the estimates on the summed runs** ([WL] `prop:large-field-weight`,
`app:constants`).  In `ZeroCouplingSetting.WLConstruction.HasSummedRuns` they are the same for all
levels, cutoffs, couplings and ensembles. -/
structure SummedRunConstants where
  /-- The bound of the two regular families at the trivial pair
  (`StepFrame.HasTrivialPairData.regular`). -/
  E : ℝ
  /-- The bound of the collected `𝐑` families (`StepFrame.HasTrivialPairData.collection`). -/
  B : ℝ
  /-- The coefficient of the allowance `C_u N_q⁴` in the pointwise majorants ([WL]
  `eq:term-majorant`). -/
  Cu : ℝ
  /-- The constant of the first regular family on the small-field term (Core
  `eq:theorem-two`). -/
  Er : ℝ
  /-- The constant of the first regular family is nonnegative. -/
  Er_nonneg : 0 ≤ Er
  /-- The rate of decay over the scales in the bound of the first regular family. -/
  b : ℝ
  /-- The rate of decay is positive. -/
  b_pos : 0 < b
  /-- The constant of the remaining regular terms on the small-field term
  (`CoreTerm.HasRemainingRegularBound`). -/
  Br : ℝ
  /-- The constant `B₃` of the minimiser (Core `thm:minimiser`), which fixes the radius
  `g / (10 B₃)` of the ball in [WL] `eq:trivial-term-lower`. -/
  B₃ : ℝ
  /-- `B₃ > 0`. -/
  B₃_pos : 0 < B₃
  /-- The constant `c_⋆` of the credits (Core `prop:large-field-factors`). -/
  cstar : ℝ
  /-- `c_⋆ > 0`. -/
  cstar_pos : 0 < cstar
  /-- The constant `C_𝖲` of the cost of a box (Core `prop:summed-factors`). -/
  CS : ℝ
  /-- `C_𝖲 ≥ 1`. -/
  one_le_CS : 1 ≤ CS

namespace ParameterConstants.TubeSetting.HistoryRun

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ}
  {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- **The estimates on a run that enter the proof of [WL] `prop:large-field-weight`**, for its
last density and the history `x`, with the constants `k`.  They are the hypotheses on the run of
`HistoryRun.IsWL.exists_hasLargeFieldMassBound`, apart from `HistoryRun.IsWL`, `1 ≤ S.k` and the
condition that `x` is a history of the tube. -/
structure HasMassInputs (R : S.HistoryRun G) (x : ℕ → ℝ) (k : SummedRunConstants) : Prop where
  /-- Half the last coupling is at most the last threshold of the tests (expected from [WL]
  `lem:tube-couplings`). -/
  half_coupling_le : ENNReal.ofReal ((S.parameterSystem x).coupling S.k / 2) ≤ R.Φ.c.ε S.k
  /-- The minimiser of the frame has the constant `B₃` of `k`. -/
  B₃_eq : R.Φ.c.minimiser.B₃ = k.B₃
  /-- The bounds of the frame at the trivial pair ([WL] `eq:constant-difference`). -/
  hasTrivialPairData : R.Φ.HasTrivialPairData S.k le_rfl k.E k.B
  /-- The constants of the terms are sums of the numbers of the boxes, up to one common constant
  (Core `lem:numbers-form`). -/
  hasNumbersForm : R.run.last.density.HasNumbersForm R.Φ.c R.Φ.s.g R.op R.K.𝔫.F.γr
  /-- The conditions of Core `prop:summed-factors` hold, and with the same numbers every term with
  large fields has the pointwise majorant of [WL] `eq:term-majorant`. -/
  exists_majorants : ∃ (heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k)
    (E₁ β' : ℝ),
    R.Φ.IsSummedSystem R.op R.hL R.s₀ R.K heM₁ E₁ β' (PC.wlCreditData k.cstar k.CS) ∧
    ∀ i : R.run.last.density.Index, (R.run.last.density.term i).label.Z S.k ≠ ∅ →
      R.Φ.HasPointwiseMajorant R.op heM₁ E₁ β' (k.Cu * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
        (R.run.last.density.term i) (R.run.last.form i)
  /-- There is a term of the trivial index without large fields, with the bounds of Core
  `eq:theorem-two` that enter [WL] `eq:trivial-term-lower`. -/
  exists_smallFieldTerm : ∃ i₀, R.run.last.index i₀ = (fun _ ↦ Density.HistoryMark.trivial) ∧
    (R.run.last.density.term i₀).label = Label.top S.cubeSystem S.k le_rfl ∧
    (R.run.last.density.term i₀).HasRegularValues R.Φ.c R.run.last.density.couplings k.Er k.b ∧
    (R.run.last.density.term i₀).HasRemainingRegularBound R.Φ.c
      R.run.last.density.couplings k.Br

end ParameterConstants.TubeSetting.HistoryRun

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants}

/-- **Every stopping run has a summed run** ([WL] `sec:identity`, `prop:large-field-weight`; Core
`thm:r-operation`): a run of the construction on the same torus and history (`HistoryRun.IsWL`),
with the estimates `HistoryRun.HasMassInputs` at the constants `k`, whose density at the stopping
step has the same mass at every label as `historyDensity`.  The constants `K` and `O` of the summed
run are chosen for each stopping run and are not tied to those of the construction. -/
def HasSummedRuns (w : P.WLConstruction T) (k : SummedRunConstants) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
    ∃ (R : S.HistoryRun G) (K : DensityConstructionConstants) (O : ROperationConstants),
      R.IsWL x K O ∧ R.HasMassInputs x k ∧
      (S.historyDensity 𝔇 β x n hn).toDensityExpansion.SameLabelMasses
        (R.density n hn).density.toDensityExpansion

end ZeroCouplingSetting.WLConstruction

/-- **The bounds of the masses from summed runs** ([WL], the proof of `prop:large-field-weight`).
The constants `c_⋆` and `c_𝔅 = 1 / (10 B₃)` of the bounds are read from `k`, and `C_f` depends on
`G`, `L` and `k` only.  The bound `γ₀` on the coupling may depend also on the block exponent `m`
and on the cost `B_h` of the history volumes.  The existence of the summed runs is assumed here
(expected from Core `thm:r-operation`). -/
theorem exists_hasLargeFieldMassBound_of_hasSummedRuns (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] (L : ℕ) [NeZero L] (k : SummedRunConstants) :
    ∃ c : LargeFieldMassConstants, ∀ (m : ℕ) (Bh : ℝ), 0 ≤ Bh → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (P : ZeroCouplingSetting G L) (T : TermConstants) (w : P.WLConstruction T),
        w.PC.m = m → w.PC.γ ≤ γ₀ → w.HasSummedRuns k → w.HasLargeFieldMassBound Bh c := by
  obtain ⟨Cf, hCf, h⟩ :=
    ParameterConstants.TubeSetting.HistoryRun.IsWL.exists_hasLargeFieldMassBound
      G L k.E k.B k.Cu k.Er k.b k.Br k.Er_nonneg k.b_pos
  have hB₃ := k.B₃_pos
  refine ⟨⟨k.cstar, k.cstar_pos, 1 / (10 * k.B₃), by positivity, Cf, hCf⟩, fun m Bh hBh ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hmain⟩ := h m Bh hBh
  refine ⟨γ₀, hγ₀, fun P T w hm hγ hw mT q hmq g hg hle A hq K hK ↦ ?_⟩
  obtain ⟨R, K', O, hR, hin, hmass⟩ := hw mT q hmq g hg hle A hq K hK
  obtain ⟨heM₁, E₁, β', hsum, hmaj⟩ := hin.exists_majorants
  obtain ⟨i₀, -, -, hb⟩ := hmain w.PC hm hγ _ _ R K' O hR
    (ZeroCouplingSetting.WLConstruction.isHistory_levelTubeSetting (by omega))
    (Nat.sub_pos_of_lt hK) hin.half_coupling_le heM₁ E₁ β' k.cstar k.CS k.one_le_CS
    hin.hasTrivialPairData hin.hasNumbersForm hsum hmaj hin.exists_smallFieldTerm
  rw [hin.B₃_eq] at hb
  exact ⟨_, hb.of_sameLabelMasses hmass⟩

/-- **The bounds of the masses for all constructions with a property `R` from their summed runs**
([WL], the proof of `prop:large-field-weight`; the order of `app:constants`).  If the constructions
with the constants `C`, a small `γ_♯`, a small `γ` and the property `R` have summed runs with the
constants `k`, then they have the bounds of the masses with constants `c` that depend on neither
`B_h` nor `γ`.  The property `R` may contain conditions on numbers that the source fixes before
`γ`, such as `K_m` (Core `def:step-regions`(vi)). -/
theorem ZeroCouplingSetting.ForallWLConstructionsBelow.exists_hasLargeFieldMassBound
    {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
    {P : ZeroCouplingSetting G L} {T : TermConstants} {C : PreCouplingConstants L} {eMc : ℕ}
    {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {R : P.WLConstruction T → Prop}
    {k : SummedRunConstants}
    (h : P.ForallWLConstructionsBelow T C eMc O Hc R (·.HasSummedRuns k)) :
    ∃ c : LargeFieldMassConstants, ∀ Bh : ℝ, 0 ≤ Bh →
      P.ForallWLConstructionsBelow T C eMc O Hc R (·.HasLargeFieldMassBound Bh c) := by
  obtain ⟨γs, hev⟩ := h
  obtain ⟨c, hc⟩ := exists_hasLargeFieldMassBound_of_hasSummedRuns G L k
  refine ⟨c, fun Bh hBh ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hmain⟩ := hc C.m Bh hBh
  refine ⟨γs, ?_⟩
  filter_upwards [hev, nhdsWithin_le_nhds (gt_mem_nhds hγ₀)] with γ hv hγ w hw hs hR
  obtain ⟨_, heq⟩ := hw.exists_PC_eq
  exact hmain P T w (by rw [heq]; rfl) (by rw [heq]; exact hγ.le) (hv w hw hs hR)

/-- **The constructions with the densities of the Core have summed runs** ([WL] `thm:densities`,
`prop:large-field-weight`; Core `thm:r-operation`, `prop:summed-factors`).  For a simple group,
every `Λ_* ≥ 2`, every odd `L ≥ L₀(Λ_*)` and every large factor `K_m` of the second threshold there
is a threshold of the constants such that for all constants with the conditions of [WL] beyond it
and every `a_⋆ > 0` there are constants `k` of the estimates, which do not depend on `q`, `K` or the
ensemble, such that every construction with these constants, a small `γ_♯`, a small `γ`, the
densities of the Core and the numbers `K_m` and `a_⋆` of its run data
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`) has
`ZeroCouplingSetting.WLConstruction.HasSummedRuns`.  Not proved.

*The order of the constants.* `K_m` (Core `def:step-regions`(vi)), which depends on `L` and `G`
only in the Core, then the constants, `a_⋆` (Core `eq:a-star`), `k`, and then `γ_♯` and `γ`. Here
`a_⋆` comes after all the constants; the sources fix it before `κ₀`, `E₀`, `A₀`, `A₁`, `C^α_0`. The
`c_⋆` of Core `prop:operation-failures` is stated there to depend on `L`, `G`, `M`, `r` and `A₁`;
`HasSupportMovedMinimiser.exists_forSmall_isCreditSystem` chooses it after `a_⋆` and `K_m`, so here
`k` may depend on both. That the run data have these two numbers is assumed here; the existence
`exists_isWLConstruction_hasDensities_of_window` provides it.

*The expected run.*  It is the run of the Core: after each fresh step the operation puts into one
term all the fresh terms, first-class choices and orientations which leave the same history.
The sum must run over all compatible fresh terms with their first-class choices and their
orientations, and over the redundant orientations of the untreated components, with the original
weights of the orientations; the second-class orientations and fields are kept.  The terms put
together are expected to have the same label after the operation in the unsummed density, so that
the mass at each label does not change.

*What is missing.*
* The equality of the label masses along the whole run.  At one step it does not follow from the
  same equality at the step before, since the next step reads more of an old term than its label.
* The estimates on the run.  `HasDensities` contains neither the values of the regular terms
  (`thm:densities`(iii), Core `eq:theorem-two`), which both bounds of the masses use, nor the
  factors of the components.  `exists_eventually_hasRegularValues` addresses the first regular
  family of the terms of `historyDensity`, for spaces of pairs whose numbers do not depend on the
  torus.  `exists_eventually_hasCoreNumbers_of_hasDensities` gives this uniformity from an open
  estimate.  The summed run needs the same uniformity. -/
theorem exists_eventually_hasSummedRuns_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ k : SummedRunConstants, P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p) (·.HasSummedRuns k) := by
  -- The masses and the labels of the terms are those of the densities of the run, which are
  -- densities of the Core (`HasDensities`, [WL] `thm:densities`), with the coefficients of the
  -- flow.
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting
  have _ := @ParameterConstants.TubeSetting.IsHistoryDensities.isConstructionDensity
  have _ := @ZeroCouplingSetting.WLConstruction.flowCoeff_eq_add
  have _ := @ParameterConstants.TubeSetting.IsHistoryDensities.historyCoeff_eq_couplingDefect
  -- `thm:densities` applies with `b̄ = b' + C_W` (`prop:construction-admissible`).
  have _ := @WLConstantConditions.A_add_δ_add_CW_le
  -- The values of the first family of regular terms at the backgrounds (Core `eq:theorem-two`).
  have _ := @exists_eventually_hasRegularValues
  -- Their right sides at `Ω = Λ_j^{∼-1}` summed over the scales and the layers, the collars
  -- included ([WL] `prop:large-field-weight`), for the nested labels of the terms.
  have _ := @Label.IsNested.sum_innerΛ_layers_le
  -- The sum of Core `eq:theorem-two` over the layers is paid by the numbers `𝖤(X)` of the
  -- components and one torus allowance for the last layer, with the coefficient bounded by
  -- `StepFrame.IsFor.cell_le` (the upper bound of `prop:large-field-weight`).
  have _ := @CoreTerm.sum_layerCount_le_sum_cellCost
  -- The factors `𝔗(X)` of the components (Core `def:component-factor`).
  have _ := @DensityTerm.ComponentForm.OuterSplitting.componentFactor
  have _ := @ParameterConstants.TubeSetting.historyForm
  -- The terms of the run at the stopping step, and the history volumes of their components
  -- (`eq:history-quantities`).
  have _ := @ZeroCouplingSetting.WLConstruction.stoppingTerms
  have _ := @StoppingTerms.historyVolume
  -- At B₀ ≥ 0 and κ ≥ κ_c + 1 the last density supplies the boundary estimate by
  -- Core `eq:countable`. It remains to control the regular and action terms on the support.
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_regular_action
  -- On the selected last density, combine the three estimates on the support and integrate
  -- at the constant of the small-field term. The construction must also supply
  -- `Density.HasNumbersForm` and `StepFrame.HasTrivialPairData` on that same run.
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_estimates
  -- For the numerical fields of `HasTrivialPairData` in `eq:constant-difference`, use
  -- a common depth bound across tori. The rate and trivial-pair membership remain inputs.
  have _ := @StepFrame.IsFor.trivialPair_regular_collection
  -- The majorants and the payment of the histories with the numbers `V^ω` (`eq:term-majorant`,
  -- `eq:history-payment`), for the summed run of the Core.
  have _ := @StepFrame.Run.HasTermMajorants.hasHistoryMajorants
  -- The label masses agree along a map of terms that keeps the labels and sums the masses over
  -- its fibres, as expected of an operation from Core `eq:r-exponentiation`.
  have _ := @DensityExpansion.sameLabelMasses_of_fibres
  -- One operation on a fresh density of the construction keeps the mass at every label: the parts
  -- with one operation index have one label. The steps and the induction remain.
  have _ := @StepFrame.IsStepOf.isFresh_indexing
  have _ := @StepFrame.IsOperationOf.sameLabelMasses
  sorry

end CoreLean.WilsonLoop
