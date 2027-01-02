module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.LargeFieldMassBound
public import CoreLean.WilsonLoop.Proof.RetainedMarks
import CoreLean.WilsonLoop.Proof.CoreRunActionBound
import CoreLean.WilsonLoop.Proof.CoreRunRegularValues
import CoreLean.WilsonLoop.Proof.CoreRunTrivialPair
import CoreLean.WilsonLoop.Proof.HistoryBoundaryCost
import CoreLean.WilsonLoop.Proof.HistoryChainWeight
import CoreLean.WilsonLoop.Proof.HistoryReduction
import CoreLean.WilsonLoop.Proof.InnerRegularLayers
import CoreLean.WilsonLoop.Proof.JointLawMasses
import CoreLean.WilsonLoop.Proof.LayerComponentCost
import CoreLean.WilsonLoop.Proof.MatchedRun
import CoreLean.WilsonLoop.Proof.RGExistence
import CoreLean.WilsonLoop.Proof.RetainedHistoryKey
import CoreLean.WilsonLoop.Proof.SmallFieldTermInputs
import CoreLean.WilsonLoop.Proof.StoppedActionData
import CoreLean.WilsonLoop.Proof.StoppingTermEstimates

/-!
# The large-field masses from a summed run — [WL] `sec:large-field-weight`

The proof of [WL] `prop:large-field-weight` uses the densities of the Core, in which the
operation sums the first-class choices (Core `thm:r-operation`).  The density `historyDensity` of
a run keeps these choices as separate terms.  The bounds of the masses speak only of the total
mass for each label with its history by descent (`eq:history-quantities`), so they pass from one
density to the other when these totals agree.

This file names the run that is needed, a *summed run*: a run of the construction on the same
history, with the estimates quoted in [WL], whose last density has the masses of
`historyDensity`.  The bounds of the masses are proved from such runs.  For a construction with the
densities of the Core the summed run is the Core run of the history: its masses are those of
`historyDensity` by the joint laws.  The estimates on it are stated and not proved.

## Main definitions

* `SummedRunConstants`: the constants of the estimates on the summed runs of a construction.
* `ParameterConstants.TubeSetting.HistoryRun.HasMassInputs`: the estimates on one run that enter
  the proof of `prop:large-field-weight`.
* `ZeroCouplingSetting.WLConstruction.HasHistorySummedRuns`: every stopping run has a summed run
  with the same mass for every label with its history by descent.
* `ZeroCouplingSetting.WLConstruction.HasSummedRuns`: the same with the masses of the labels only.
* `ZeroCouplingSetting.WLConstruction.HasRunMassInputs`: every Core run of a stopping run has the
  estimates.

## Main statements

* `exists_hasHistoryMassBound_of_hasHistorySummedRuns`,
  `exists_hasLargeFieldMassBound_of_hasSummedRuns`: summed runs give the bounds of the masses, with
  the volumes by descent and with those read from the labels.
* `ZeroCouplingSetting.ForallWLConstructionsBelow.exists_hasHistoryMassBound`,
  `ZeroCouplingSetting.ForallWLConstructionsBelow.exists_hasLargeFieldMassBound`: the same for all
  constructions with given constants and a given property, at small couplings.
* `ZeroCouplingSetting.WLConstruction.HasDensities.hasHistorySummedRuns`: a construction with the
  densities of the Core has summed runs with the same masses for labels with histories, if its Core
  runs have the estimates.
* `exists_eventually_hasRunMassInputs_of_hasDensities`: the estimates on the Core runs.  Not proved.
* `exists_eventually_hasHistorySummedRuns_of_hasDensities`: the constructions with the densities of
  the Core have summed runs with the same masses for labels with histories, from the two former.
* `exists_eventually_hasSummedRuns_of_hasDensities`: the same for the labels, from the former.

## Implementation notes

* The equality of the masses is asked of *some* run.  It is not a consequence of
  `HistoryRun.IsWL`: the relation of a step to the old density (`StepFrame.IsStepOf`) fixes the
  integrals of the new terms summed over the regions of one old term, not the mass at one label.
  For a Core run it follows from its joint laws with the history (`HasJointLaws.sameHistoryMasses`),
  which `IsHistoryCoreRun` assumes.
* Equal masses of the labels do not give the bounds with the volumes by descent: those volumes are
  not functions of the label.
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

/-- For [WL] `eq:history-quantities` and `prop:large-field-weight`, a map to a summed run
that sends the retained marks to its indices preserves the histories by descent. The map,
label preservation and the mass sums over its fibres are assumed here (expected from the
steps and Core `eq:r-exponentiation`). -/
theorem sameHistoryMasses_of_fibres_of_index_eq (R : S.HistoryRun G)
    (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (n : ℕ) (hn : n ≤ S.k)
    (π : (S.historyDensity 𝔇 β x n hn).Index → (R.density n hn).density.Index)
    (hl : ∀ i, ((R.density n hn).density.term (π i)).label =
      ((S.historyDensity 𝔇 β x n hn).term i).label)
    (hi : ∀ i, (R.density n hn).index (π i) =
      𝔇.retainedMarks (Density.initialForm (S.parameterSystem x).coupling)
        (historyCoeff β x) n hn i)
    (hm : ∀ j, ((R.density n hn).density.term j).mass =
      ∑' i : {i // π i = j}, ((S.historyDensity 𝔇 β x n hn).term i.1).mass) :
    (S.historyDensity 𝔇 β x n hn).toDensityExpansion.SameHistoryMasses
      (R.density n hn).density.toDensityExpansion (S.descentRegions 𝔇 β x n hn)
      (R.descentRegions n hn) := by
  refine DensityExpansion.sameHistoryMasses_of_fibres π hl (fun i ↦ ?_) hm
  refine RegionHistory.ext (funext fun j ↦ ?_)
  rcases le_or_gt j n with hj | hj
  · refine (R.run.descentRegions_Z_eq_stepSites_index n hn (π i) j hj).trans ?_
    rw [S.descentRegions_Z 𝔇 β x n hn i hj]
    exact (congrArg (CubeSystem.stepSites · j) (hi i)).trans
      (𝔇.stepSites_retainedMarks _ _ n hn i hj)
  · rw [RegionHistory.Z_of_lt _ _ hj, RegionHistory.Z_of_lt _ _ hj]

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

/-- **Every stopping run has a summed run with the same histories** ([WL] `sec:identity`,
`eq:history-quantities`, `prop:large-field-weight`; Core `thm:r-operation`): as `HasSummedRuns`, and
the density of the summed run has the same mass as `historyDensity` for every label together with a
history of regions, the histories of the terms on both sides being those by descent
(`TubeSetting.descentRegions`, `HistoryRun.descentRegions`). -/
def HasHistorySummedRuns (w : P.WLConstruction T) (k : SummedRunConstants) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
    ∃ (R : S.HistoryRun G) (K : DensityConstructionConstants) (O : ROperationConstants),
      R.IsWL x K O ∧ R.HasMassInputs x k ∧
      (S.historyDensity 𝔇 β x n hn).toDensityExpansion.SameHistoryMasses
        (R.density n hn).density.toDensityExpansion (S.descentRegions 𝔇 β x n hn)
        (R.descentRegions n hn)

/-- Summed runs with the same masses for labels with histories have the same masses of the labels
([WL] `eq:term-integral`). -/
theorem HasHistorySummedRuns.hasSummedRuns {w : P.WLConstruction T} {k : SummedRunConstants}
    (h : w.HasHistorySummedRuns k) : w.HasSummedRuns k :=
  h.mono fun _ _ _ _ _ _ ⟨R, K, O, hR, hin, hm⟩ ↦ ⟨R, K, O, hR, hin, hm.sameLabelMasses⟩

/-- **Every Core run of a stopping run has the estimates of [WL] `prop:large-field-weight`**
(`HistoryRun.HasMassInputs`) at the constants `k`, for the Core runs with the constants `K` and the
numbers `F` (`IsCoreRun`; [WL] `thm:densities`(ii)–(iii)). -/
def HasRunMassInputs (w : P.WLConstruction T) (K : DensityConstructionConstants)
    (F : CoreRunNumbers G L) (k : SummedRunConstants) : Prop :=
  w.ForallStoppingRuns fun S _ _ x _ _ ↦
    ∀ R : S.HistoryRun G, w.IsCoreRun K F S x R → R.HasMassInputs x k

/-- The mass of `ϱ_{K'}` is finite at every stopping run of every construction ([WL]
`thm:densities`(i), `eq:term-integral`). -/
theorem forallStoppingRuns_totalMass_ne_top (w : P.WLConstruction T) :
    w.ForallStoppingRuns fun S 𝔇 β x n hn ↦ (S.historyDensity 𝔇 β x n hn).totalMass ≠ ⊤ := by
  intro mT q hmq g hg hle _ _ K' hK'
  have hk : K' - w.rg.stoppingIndex g q + w.rg.stoppingIndex g q ≤ K' := by omega
  exact ParameterConstants.TubeSetting.totalMass_historyDensity_ne_top _ _ _ _
    (w.runFamily.isRunData _) (w.isOperationNumbers_levelTubeSetting hk hmq)
    (isHistory_levelTubeSetting hk) le_rfl (w.isStepNumbers_levelTubeSetting hk)

/-- **The Core runs are summed runs** ([WL] `sec:identity`, `eq:history-quantities`; Core
`thm:r-operation`, `eq:r-exponentiation`): the Core run of a stopping run is a run of the
construction, and its joint laws give it the masses of `historyDensity` for labels with histories
(`HasJointLaws.sameHistoryMasses`).  So a construction with the densities of the Core has summed
runs if its Core runs have the estimates. -/
theorem HasDensities.hasHistorySummedRuns {w : P.WLConstruction T}
    {K : DensityConstructionConstants} {F : CoreRunNumbers G L} {k : SummedRunConstants}
    (h : w.HasDensities K F) (hin : w.HasRunMassInputs K F k) : w.HasHistorySummedRuns k := by
  intro mT q hmq g hg hle A hA K' hK'
  obtain ⟨R, hR⟩ := h.forallStoppingRuns_exists_isCoreRun mT q hmq g hg hle A hA K' hK'
  exact ⟨R, K, _, hR.isWL, hin mT q hmq g hg hle A hA K' hK' R hR,
    hR.hasJointLaws.sameHistoryMasses _ _
      (w.forallStoppingRuns_totalMass_ne_top mT q hmq g hg hle A hA K' hK')⟩

end ZeroCouplingSetting.WLConstruction

/-- **The bounds of the masses on a summed run, with the volumes by descent** ([WL], the proof of
`prop:large-field-weight`).  The constants `c_⋆` and `c_𝔅 = 1 / (10 B₃)` of the bounds are read from
`k`, and `C_f` depends on `G`, `L` and `k` only.  The bound `γ₀` on the coupling may depend also on
the block exponent `m` and on the cost `B_h` of the history volumes. -/
theorem ParameterConstants.TubeSetting.HistoryRun.exists_hasHistoryMassBound_of_hasMassInputs
    (G : GaugeGroup N) [NeZero N] [CompactSpace G.carrier] (L : ℕ) (k : SummedRunConstants) :
    ∃ c : LargeFieldMassConstants, ∀ (m : ℕ) (Bh : ℝ), 0 ≤ Bh → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (PC : ParameterConstants L), PC.m = m → PC.γ ≤ γ₀ → ∀ (S : PC.TubeSetting) (x : ℕ → ℝ)
        (R : S.HistoryRun G) (K : DensityConstructionConstants) (O : ROperationConstants),
        R.IsWL x K O → S.tube.IsHistory S.K S.k x → 1 ≤ S.k → R.HasMassInputs x k →
        ∃ s, (R.density S.k le_rfl).density.toDensityExpansion.HasHistoryMassBound le_rfl
          (R.descentRegions S.k le_rfl) Bh (c.Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
          (c.cstar / 4 * Real.log (S.ref S.k ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
          (2 * 52 ^ 4 * Real.log (S.ref S.k ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
          (c.cB * (S.parameterSystem x).coupling S.k) s := by
  obtain ⟨Cf, hCf, h⟩ :=
    ParameterConstants.TubeSetting.HistoryRun.IsWL.exists_hasHistoryMassBound
      G L k.E k.B k.Cu k.Er k.b k.Br k.Er_nonneg k.b_pos
  have hB₃ := k.B₃_pos
  refine ⟨⟨k.cstar, k.cstar_pos, 1 / (10 * k.B₃), by positivity, Cf, hCf⟩, fun m Bh hBh ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hmain⟩ := h m Bh hBh
  refine ⟨γ₀, hγ₀, fun PC hm hγ S x R K O hR hx hk hin ↦ ?_⟩
  obtain ⟨heM₁, E₁, β', hsum, hmaj⟩ := hin.exists_majorants
  obtain ⟨i₀, -, -, hb⟩ := hmain PC hm hγ S x R K O hR hx hk hin.half_coupling_le heM₁ E₁ β'
    k.cstar k.CS k.one_le_CS hin.hasTrivialPairData hin.hasNumbersForm hsum hmaj
    hin.exists_smallFieldTerm
  rw [hin.B₃_eq] at hb
  exact ⟨_, hb⟩

-- Both transfers use the same constants, coupling threshold and normalisation on the summed run.
private theorem exists_massBounds_of_summedRuns (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] (L : ℕ) [NeZero L] (k : SummedRunConstants) :
    ∃ c : LargeFieldMassConstants, ∀ (m : ℕ) (Bh : ℝ), 0 ≤ Bh → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (P : ZeroCouplingSetting G L) (T : TermConstants) (w : P.WLConstruction T),
        w.PC.m = m → w.PC.γ ≤ γ₀ →
        (w.HasHistorySummedRuns k → w.HasHistoryMassBound Bh c) ∧
        (w.HasSummedRuns k → w.HasLargeFieldMassBound Bh c) := by
  obtain ⟨c, h⟩ :=
    ParameterConstants.TubeSetting.HistoryRun.exists_hasHistoryMassBound_of_hasMassInputs G L k
  refine ⟨c, fun m Bh hBh ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hmain⟩ := h m Bh hBh
  refine ⟨γ₀, hγ₀, fun P T w hm hγ ↦ ?_⟩
  constructor
  all_goals
    intro hw mT q hmq g hg hle A hq K hK
    obtain ⟨R, K', O, hR, hin, hmass⟩ := hw mT q hmq g hg hle A hq K hK
    obtain ⟨s, hs⟩ := hmain w.PC hm hγ _ _ R K' O hR
      (ZeroCouplingSetting.WLConstruction.isHistory_levelTubeSetting (by omega))
      (Nat.sub_pos_of_lt hK) hin
  · exact ⟨s, hs.of_sameHistoryMasses hmass⟩
  · exact ⟨s, (hs.hasLargeFieldMassBound hBh fun i ↦
      R.run.genealogy.dominates_descentRegions ⟨le_rfl, i⟩).of_sameLabelMasses hmass⟩

/-- **The bounds of the masses with the volumes by descent from summed runs** ([WL], the proof of
`prop:large-field-weight`, `eq:history-quantities`), with the order of the constants of
`exists_hasHistoryMassBound_of_hasMassInputs`.  The existence of the summed runs is assumed here
(expected from Core `thm:r-operation`). -/
theorem exists_hasHistoryMassBound_of_hasHistorySummedRuns (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] (L : ℕ) [NeZero L] (k : SummedRunConstants) :
    ∃ c : LargeFieldMassConstants, ∀ (m : ℕ) (Bh : ℝ), 0 ≤ Bh → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (P : ZeroCouplingSetting G L) (T : TermConstants) (w : P.WLConstruction T),
        w.PC.m = m → w.PC.γ ≤ γ₀ → w.HasHistorySummedRuns k → w.HasHistoryMassBound Bh c := by
  obtain ⟨c, h⟩ := exists_massBounds_of_summedRuns G L k
  exact ⟨c, fun m Bh hBh ↦ (h m Bh hBh).imp fun _ hγ ↦
    ⟨hγ.1, fun P T w hm hw ↦ (hγ.2 P T w hm hw).1⟩⟩

/-- **The bounds of the masses from summed runs** ([WL], the proof of `prop:large-field-weight`),
with the volumes read from the labels, and the order of the constants of
`exists_hasHistoryMassBound_of_hasMassInputs`.  Here equal masses of the labels suffice.  The
existence of the summed runs is assumed here (expected from Core `thm:r-operation`). -/
theorem exists_hasLargeFieldMassBound_of_hasSummedRuns (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] (L : ℕ) [NeZero L] (k : SummedRunConstants) :
    ∃ c : LargeFieldMassConstants, ∀ (m : ℕ) (Bh : ℝ), 0 ≤ Bh → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (P : ZeroCouplingSetting G L) (T : TermConstants) (w : P.WLConstruction T),
        w.PC.m = m → w.PC.γ ≤ γ₀ → w.HasSummedRuns k → w.HasLargeFieldMassBound Bh c := by
  obtain ⟨c, h⟩ := exists_massBounds_of_summedRuns G L k
  exact ⟨c, fun m Bh hBh ↦ (h m Bh hBh).imp fun _ hγ ↦
    ⟨hγ.1, fun P T w hm hw ↦ (hγ.2 P T w hm hw).2⟩⟩

/-- Small couplings for a consequence of a property of the constructions: if the constructions with
the constants `C`, a small `γ_♯`, a small `γ` and the property `R` have the property `Q`, and `Q`
implies `Q'` for the block exponent of `C` and `γ ≤ γ₀`, then they have `Q'` ([WL]
`app:constants`). -/
theorem ZeroCouplingSetting.ForallWLConstructionsBelow.mono_of_le
    {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
    {P : ZeroCouplingSetting G L} {T : TermConstants} {C : PreCouplingConstants L} {eMc : ℕ}
    {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {R Q Q' : P.WLConstruction T → Prop}
    (h : P.ForallWLConstructionsBelow T C eMc O Hc R Q) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hQ : ∀ w : P.WLConstruction T, w.PC.m = C.m → w.PC.γ ≤ γ₀ → Q w → Q' w) :
    P.ForallWLConstructionsBelow T C eMc O Hc R Q' := by
  obtain ⟨γs, hev⟩ := h
  refine ⟨γs, ?_⟩
  filter_upwards [hev, nhdsWithin_le_nhds (gt_mem_nhds hγ₀)] with γ hv hγ w hw hs hR
  obtain ⟨_, heq⟩ := hw.exists_PC_eq
  exact hQ w (by rw [heq]; rfl) (by rw [heq]; exact hγ.le) (hv w hw hs hR)

private theorem ZeroCouplingSetting.ForallWLConstructionsBelow.exists_massBound_of_le
    {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
    {P : ZeroCouplingSetting G L} {T : TermConstants} {C : PreCouplingConstants L} {eMc : ℕ}
    {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {R : P.WLConstruction T → Prop}
    {Q : ∀ {P : ZeroCouplingSetting G L} {T : TermConstants}, P.WLConstruction T → Prop}
    {B : ∀ {P : ZeroCouplingSetting G L} {T : TermConstants},
      P.WLConstruction T → ℝ → LargeFieldMassConstants → Prop}
    (h : P.ForallWLConstructionsBelow T C eMc O Hc R Q)
    (hb : ∃ c : LargeFieldMassConstants, ∀ (m : ℕ) (Bh : ℝ), 0 ≤ Bh → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (P : ZeroCouplingSetting G L) (T : TermConstants) (w : P.WLConstruction T),
        w.PC.m = m → w.PC.γ ≤ γ₀ → Q w → B w Bh c) :
    ∃ c : LargeFieldMassConstants, ∀ Bh : ℝ, 0 ≤ Bh →
      P.ForallWLConstructionsBelow T C eMc O Hc R (fun w ↦ B w Bh c) := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨c, fun Bh hBh ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hmain⟩ := hc C.m Bh hBh
  exact h.mono_of_le hγ₀ (hmain P T)

/-- **The bounds of the masses with the volumes by descent for all constructions with a property
`R` from their summed runs** ([WL], the proof of `prop:large-field-weight`; the order of
`app:constants`), as `ForallWLConstructionsBelow.exists_hasLargeFieldMassBound`. -/
theorem ZeroCouplingSetting.ForallWLConstructionsBelow.exists_hasHistoryMassBound
    {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
    {P : ZeroCouplingSetting G L} {T : TermConstants} {C : PreCouplingConstants L} {eMc : ℕ}
    {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {R : P.WLConstruction T → Prop}
    {k : SummedRunConstants}
    (h : P.ForallWLConstructionsBelow T C eMc O Hc R (·.HasHistorySummedRuns k)) :
    ∃ c : LargeFieldMassConstants, ∀ Bh : ℝ, 0 ≤ Bh →
      P.ForallWLConstructionsBelow T C eMc O Hc R (·.HasHistoryMassBound Bh c) :=
  h.exists_massBound_of_le (Q := fun w ↦ w.HasHistorySummedRuns k)
    (B := fun w ↦ w.HasHistoryMassBound)
    (exists_hasHistoryMassBound_of_hasHistorySummedRuns G L k)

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
      P.ForallWLConstructionsBelow T C eMc O Hc R (·.HasLargeFieldMassBound Bh c) :=
  h.exists_massBound_of_le (Q := fun w ↦ w.HasSummedRuns k)
    (B := fun w ↦ w.HasLargeFieldMassBound)
    (exists_hasLargeFieldMassBound_of_hasSummedRuns G L k)

/-- **The Core runs of the constructions with the densities of the Core have the estimates of [WL]
`prop:large-field-weight`** ([WL] `thm:densities`(iii), `eq:term-majorant`,
`eq:constant-difference`, `eq:trivial-term-lower`; Core `eq:theorem-two`, `lem:numbers-form`,
`prop:summed-factors`).  For a simple group, every `Λ_* ≥ 2`, every odd `L ≥ L₀(Λ_*)` and every
large factor `K_m` of the second threshold there is a threshold of the constants such that for all
constants with the conditions of
[WL] beyond it and every `a_⋆ > 0` there are constants `k` of the estimates, which do not depend on
`q`, `K` or the ensemble, such that every construction with these constants, a small `γ_♯`, a small
`γ`, the densities of the Core and the numbers `K_m`, `a_⋆`, `s` and `M₀` of its run data
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`) has
`ZeroCouplingSetting.WLConstruction.HasRunMassInputs`.  Not proved.

*The order of the constants.* `K_m` (Core `def:step-regions`(vi)), which depends on `L` and `G`
only in the Core, then the constants, `a_⋆` (Core `eq:a-star`), `k`, and then `γ_♯` and `γ`. Here
`a_⋆` comes after all the constants; the sources fix it before `κ₀`, `E₀`, `A₀`, `A₁`, `C^α_0`. The
`c_⋆` of Core `prop:operation-failures` is stated there to depend on `L`, `G`, `M`, `r` and `A₁`;
`HasSupportMovedMinimiser.exists_forSmall_isCreditSystem` chooses it after `a_⋆` and `K_m`, so here
`k` may depend on both, and on the numbers `s` and `M₀` of the box, which come with `a_⋆`. That the
run data have these numbers is assumed here; the existence
`exists_isWLConstruction_hasDensities_of_window` provides it.

*The run.*  It is a run of the Core: after each fresh step the operation puts into one term all the
fresh terms, first-class choices and orientations which leave the same history.

*What is there.*  The spaces of pairs have the numbers `p.core`, which do not depend on the torus,
and the run satisfies the conditions for summing the factors of the components at the numbers
`E₁`, `β'`, `c_⋆`, `C_𝖲` of `p.core` (`IsHistoryCoreRun.exists_isSummedSystem`, assumed there).  The
form of the constants of the terms (Core `lem:numbers-form`) is
`IsHistoryCoreRun.hasNumbersForm`, a clause assumed of every Core run.  The half-coupling test is
`IsHistoryCoreRun.half_coupling_le`, the term of small fields is
`ZeroCouplingSetting.WLConstruction.forallStoppingRuns_exists_isSmallFieldIndex`, the first
regular family is bounded by
`exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun`, and the bounds of the
frame at the trivial pair (`eq:constant-difference`) are
`exists_eventually_hasTrivialPairData_of_isHistoryCoreRun`.

*The radii.*  The clauses `IsHistoryCoreRun.collectionRadii_eq` and
`IsHistoryCoreRun.hasOperationRadii` give the frame of every Core run the radii of Core
`lem:collection-depth` and `def:evaluation-pairs` at the numbers `p.core.radii`, which are fixed
before `γ`.  The statement needs them.  The bound `HasTrivialPairData.collection` reads the depth of
every scale up to the last, and the depth of the last scale enters no term of the run: without the
first clause it is arbitrary, and no `k` serves all the runs.

*What is missing.*
* The conditions of Core `prop:summed-factors` at the constants of the majorants.
  `HasMassInputs.exists_majorants` asks for them and for the majorants at the same `E₁`, `β'`, and
  the run has them at the numbers `E₁`, `β'`, `c_⋆`, `C_𝖲` of `p.core` only, which are not tied to
  the constant `E₁(β')` of the sums of the regular terms (Core `eq:theorem-two`).  The system is to
  be carried to a larger `E₁`, with a larger `C_𝖲`, a smaller `c_⋆` and a small `γ`, whatever the
  signs of `E₁` and `β'` in `p.core`: for large `E₂` the cost `𝖤` at the new numbers is the old one
  plus the cost at positive numbers, and `CoreTerm.cellCost_step_le` bounds the growth of this extra
  cost in a step.  For the untreated factors and those of the second class half of the gain
  `c_⋆ ℓ^{p_⋆}` is to pay for it; the bounds of the factors of the old system, which the second
  class needs, are `StepFrame.Run.factorBounds`.
* The rest of Core `eq:theorem-two`, the second family and the `𝐑`-terms, which both bounds of the
  masses use, for every term of the run.  It is to come from `StepFrame.exists_norm_secondPartIn_le`
  and `StepFrame.exists_norm_rPartIn_le`, whose constants read the radii of the frame, fixed by the
  second clause; so the constant is uniform in the history.  In the first of these the least
  block size comes before the constants of the derived configurations, as here.  The counterterm is
  paid as in Core `cor:totals`, with the bound of `β^c_j` of
  `ConstructionConstants.IsCollectedCoeff`.  On the term of small fields the estimate is
  `exists_eventually_hasRemainingRegularBound_of_hasDensities`, not proved.
* The pointwise majorants of the terms with large fields (`eq:term-majorant`), from these estimates.
  The part of the action and of the relic terms is proved
  (`exists_eventually_action_le_prod_massDensity`). -/
theorem exists_eventually_hasRunMassInputs_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ k : SummedRunConstants, P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
        (·.HasRunMassInputs K p.core k) := by
  -- The densities of the run are densities of the Core, without defects of the couplings along the
  -- flow ([WL] `thm:densities`).
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.isDensity
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.hasCoreNumbers
  have _ := @ZeroCouplingSetting.WLConstruction.flowCoeff_eq_add
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.couplingDefect_eq_zero
  -- `thm:densities` applies with `b̄ = b' + C_W` (`prop:construction-admissible`).
  have _ := @WLConstantConditions.A_add_δ_add_CW_le
  -- The half-coupling test and the term of small fields ([WL] `lem:tube-couplings`, Core
  -- `lem:numbers-form`).
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.half_coupling_le
  have _ := @ZeroCouplingSetting.WLConstruction.forallStoppingRuns_exists_isSmallFieldIndex
  -- The values of the first family of regular terms at the backgrounds (Core `eq:theorem-two`).
  have _ := @exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun
  have _ := @exists_eventually_hasRegularValues_stoppingRuns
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
  -- The premise on the action and the relic terms, on every term of the Core runs (the remark after
  -- Core `def:component-factor`), with the constant `2a_⋆` of the run.
  have _ := @exists_eventually_action_le_prod_massDensity
  -- On the selected last density, combine the three estimates on the support and integrate
  -- at the constant of the small-field term. The numbers form is a clause of the Core run.
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_estimates
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.hasNumbersForm
  -- The bounds of the frame at the trivial pair (`eq:constant-difference`), with `E` and `B` fixed
  -- before `γ`: the field `HasMassInputs.hasTrivialPairData` for every Core run.
  have _ := @exists_eventually_hasTrivialPairData_of_isHistoryCoreRun
  -- The majorants and the payment of the histories with the numbers `V^ω` (`eq:term-majorant`,
  -- `eq:history-payment`), for the summed run of the Core.
  have _ := @StepFrame.Run.HasTermMajorants.hasHistoryMajorants
  sorry

/-- **The constructions with the densities of the Core have summed runs with the same histories**
([WL] `thm:densities`, `eq:history-quantities`, `prop:large-field-weight`; Core
`thm:r-operation`, `prop:summed-factors`), with the constants in the order of
`exists_eventually_hasRunMassInputs_of_hasDensities`, which is not proved and from which this
follows: the summed runs are the Core runs
(`ZeroCouplingSetting.WLConstruction.HasDensities.hasHistorySummedRuns`). -/
theorem exists_eventually_hasHistorySummedRuns_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ k : SummedRunConstants, P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p) (·.HasHistorySummedRuns k) := by
  have := hsimple.neZero
  exact (exists_eventually_hasRunMassInputs_of_hasDensities G hsimple Λstar L hΛ hOdd hL).mono
    fun _ _ _ _ _ _ _ _ _ ⟨k, hk⟩ ↦ ⟨k, hk.mono fun _ hw h ↦ hw.1.hasHistorySummedRuns h⟩

/-- **The constructions with the densities of the Core have summed runs** ([WL] `thm:densities`,
`prop:large-field-weight`; Core `thm:r-operation`, `prop:summed-factors`), with the masses of the
labels (`ZeroCouplingSetting.WLConstruction.HasSummedRuns`) and the constants in the order of
`exists_eventually_hasHistorySummedRuns_of_hasDensities`, from which this follows. -/
theorem exists_eventually_hasSummedRuns_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ k : SummedRunConstants, P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p) (·.HasSummedRuns k) := by
  have := hsimple.neZero
  -- A matched run would give the label masses directly, without the histories by descent.
  have _ := @ParameterConstants.TubeSetting.IsMatchedRun.sameLabelMasses
  -- So would a map from the retained marks to the indices of the run, with the histories.
  have _ := @ParameterConstants.TubeSetting.HistoryRun.sameHistoryMasses_of_fibres_of_index_eq
  exact (exists_eventually_hasHistorySummedRuns_of_hasDensities G hsimple Λstar L hΛ hOdd hL).mono
    fun _ _ _ _ _ _ _ _ _ ⟨k, hk⟩ ↦ ⟨k, hk.mono fun _ _ h ↦ h.hasSummedRuns⟩

end CoreLean.WilsonLoop
