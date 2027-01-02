module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.StageRoomNumbers

/-!
# The data of a construction on the tori of a chain run — [WL] `def:construction`

A chain run (`ParameterConstants.ChainRunSetting`) has run data on every tube setting of its tube
and cutoff, but its clauses concern the data at its own setting. [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) recovers the step factors from the
words on the torus of the loop, its covers and its dilations (`eq:recover-step`), and there the data
are those of one construction (`def:construction`, `lem:infinite-volume`). This file states the
clauses on all these tori. They are the premise of the statements along a run.

## Main definitions

* `RunData.HasFreshWidths`: the operation of every order has the width of the fresh density.
* `ParameterConstants.ChainRunSetting.HasDataOn`: the clauses on one tube setting.
* `ParameterConstants.ChainRunSetting.HasDataOnTori`: the clauses on every tube setting of the tube
  and the cutoff whose order is at most that of the run and whose torus admits its order.

## Implementation notes

`Proof/ChainRunTori.lean` proves that the recovery of the step factors reads only these tori. A
construction has the data on the run of every target
(`ZeroCouplingSetting.WLConstruction.hasDataOnTori_levelChainRunSetting`,
`Proof/LevelChainRun.lean`).

## References

* [WL] `def:construction`, `eq:recover-step`, `lem:infinite-volume`, `thm:densities`,
  `app:constants`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The operation of every order has the width of the fresh density of this order** (Core
`def:treated-components`(v), the remark before `prop:step-locality`; `CubeSystem.freshWidth`). The
source derives the width of the operation from the scale; the run of a chain run setting may have
any width `≥ 3`. The run data of a construction have this width
(`ParameterConstants.RunFamily.IsSettingRun.width_eq`). -/
def RunData.HasFreshWidths {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {C : CubeSystem} (𝔇 : RunData C G) : Prop :=
  ∀ j, (𝔇.op j).width = C.freshWidth j

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {K : DensityConstructionConstants} {p : FixedNumbers G L}

/-! ### The data on the tori -/

/-- **The data of a chain run on one tube setting `S` of its tube and cutoff are those of a
construction** ([WL] `def:construction`, `thm:densities`, `app:constants`), with the constants `K`
of the densities and the fixed numbers `p`. These are the clauses of a chain run at its own setting
(`ChainRunSetting`), the numbers with which the stages of the operation have room, the numbers
`K_m`, `a_⋆`, `s`, `M₀`, the widths of the fresh densities, the constants of the densities, and a
run of Core `thm:inductive` for the coefficients and the history of the chain run.

Properties of a construction which are not among the clauses: the radii of the run data
(`TubeSetting.HasFixedRadii`), one choice of the frame numbers of the Core run for all tori (the
run is existential on each `S`), the agreement of the regular families on two tori
([WL] `lem:infinite-volume`(ii)), and the data which the run data leave free
(`Proof/HistoryDensity.lean`): the range `r_m` of the mean, the transport rule of the constants, the
integrals over the old fields and the coefficients. -/
structure HasDataOn (Z : PC.ChainRunSetting G P eMc O Hc) (K : DensityConstructionConstants)
    (p : FixedNumbers G L) (S : PC.TubeSetting) (hS : S.tube = Z.tube ∧ S.K = Z.K) : Prop where
  /-- The steps of the history carry the numbers of the run. -/
  isStepNumbers : ∀ j < S.k,
    (Z.run.runData ⟨S, hS⟩).IsStepNumbers (S.parameterSystem Z.run.x).coupling j
  /-- The numbers of `thm:minimiser` are those of `P`, with the block size `L^{eMc}` and the numbers
  `O` of `lem:old-tests`. -/
  hasPreCouplingNumbers : (Z.run.runData ⟨S, hS⟩).HasPreCouplingNumbers P.K eMc O
  /-- Core `prop:history-regular`(i) holds at the numbers of the run data, with its hypotheses. -/
  hasRegularHistories : S.HasRegularHistories (Z.run.runData ⟨S, hS⟩)
  /-- The hypotheses of Core `thm:r-operation` on the numbers. -/
  isOperationNumbers : S.IsOperationNumbers (Z.run.runData ⟨S, hS⟩)
  /-- The conditions on the numbers with which the stages of the operation have room (Core
  `sec:constants`), among them those of `lem:operation-tests` and `prop:box-background`(i). -/
  isStageRoomNumbers : S.IsStageRoomNumbers (Z.run.runData ⟨S, hS⟩)
  /-- Core `prop:history-regular`(ii) holds with the numbers `Hc`, with its hypotheses. -/
  hasPlaquetteHistories : S.HasPlaquetteHistories (Z.run.runData ⟨S, hS⟩) Hc
  /-- The numbers `K_m`, `a_⋆`, `s` and `M₀` are those of `p`. -/
  hasFixedNumbers : (Z.run.runData ⟨S, hS⟩).HasFixedNumbers p
  /-- The operations have the widths of the fresh densities. -/
  hasFreshWidths : (Z.run.runData ⟨S, hS⟩).HasFreshWidths
  /-- The constants of the densities are those of the constants `K` of the construction. -/
  isConstructionConstants : (Z.run.runData ⟨S, hS⟩).c.IsConstructionConstants K S.ref
  /-- The history has a run of Core `thm:inductive` on the torus of `S`, with the coefficients of
  the chain run. They determine `βc`, which is therefore the same on all tori. -/
  exists_isHistoryCoreRun : ∃ (βc : ℕ → (ℕ → ℝ) → ℝ) (R : S.HistoryRun G),
    Z.run.β = P.historyStepBeta (PC.tubeThreshold Z.tube Z.K) + βc ∧
    S.IsHistoryCoreRun (Z.run.runData ⟨S, hS⟩) K p.core
      (P.historyStepBeta (PC.tubeThreshold Z.tube Z.K)) βc Z.run.x R

/-- The conditions on the numbers for Core `lem:operation-tests` and `prop:box-background`(i). -/
theorem HasDataOn.isTestedOperationNumbers {Z : PC.ChainRunSetting G P eMc O Hc}
    {S : PC.TubeSetting} {hS : S.tube = Z.tube ∧ S.K = Z.K} (h : Z.HasDataOn K p S hS) :
    S.IsTestedOperationNumbers (Z.run.runData ⟨S, hS⟩) :=
  h.isStageRoomNumbers.toIsTestedOperationNumbers

/-- **The data of a construction on every torus which the recovery of the step factors reads**
([WL] `def:construction`: "the densities of the construction on a torus of `𝔗_∞` are defined up to
the last step which the torus admits"; `eq:recover-step`): `HasDataOn` on every tube setting of the
tube and the cutoff whose order is at most that of the run and whose torus admits its order.

This is the premise on the runs in `TubeSetting.InductiveStepAt`, `TubeSetting.ForallRunsAt` and the
definitions which share their quantifiers. The clauses at the setting of the run alone do not
suffice there (`exists_hasStepDensities_not_hasDataOnTori`, `Proof/ChainRunTori.lean`). That a run
with the data exists at positive orders is not proved here. -/
def HasDataOnTori (Z : PC.ChainRunSetting G P eMc O Hc) (K : DensityConstructionConstants)
    (p : FixedNumbers G L) : Prop :=
  ∀ (S : PC.TubeSetting) (hS : S.tube = Z.tube ∧ S.K = Z.K), S.k ≤ Z.k → S.Admits →
    Z.HasDataOn K p S hS

namespace HasDataOnTori

variable {Z : PC.ChainRunSetting G P eMc O Hc}

/-- The setting of the run is one of the tube settings with the data. -/
theorem self (h : Z.HasDataOnTori K p) : Z.HasDataOn K p Z.setting Z.setting_eq :=
  h _ _ le_rfl Z.admits

/-- The data on all tori contain the numbers `K_m`, `a_⋆`, `s` and `M₀` of the run
([WL] `app:constants`). -/
theorem hasFixedNumbers (h : Z.HasDataOnTori K p) : Z.runData.HasFixedNumbers p :=
  h.self.hasFixedNumbers

/-- The data on all tori contain the widths of the operations of the run (Core
`def:treated-components`(v)). -/
theorem hasFreshWidths (h : Z.HasDataOnTori K p) : Z.runData.HasFreshWidths :=
  h.self.hasFreshWidths

end HasDataOnTori

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
