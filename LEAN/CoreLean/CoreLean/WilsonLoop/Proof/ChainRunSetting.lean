module

public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.OperationNumbers
public import CoreLean.WilsonLoop.Proof.PlaquetteHistories
public import CoreLean.WilsonLoop.Proof.StageRoomNumbers

/-!
# A chain run of the construction on a tube setting, and the fields of the terms of its densities

The statements along the run of the construction ([WL] `def:construction`, `thm:inductive-step`)
quantify over a tube, a cutoff `K`, a chain run of the tube and the cutoff (`ChainRun`), a tube
setting of the tube and the cutoff, and ask that the history of the run be a history of the tube
whose steps carry the numbers of the run (`IsStepNumbers`).  The run data are those of the
construction: they have the numbers of `thm:minimiser` of the setting `P` of the zero coupling, a
block size `M_c` and numbers `O` of `lem:old-tests`, and the Core's hypotheses of
`prop:history-regular`(i) and of `thm:r-operation` on them, as `RunFamily.IsWLRun` asks, and those
of `prop:history-regular`(ii) with numbers `Hc` chosen with `M_c` and `O`.  The
statements about the terms of the densities `ϱ^h_n` of the run then quantify over a step
`1 ≤ n ≤ k`, a term and a field of its support.  This file bundles these data.

## Main definitions

* `CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting`: a chain run of the construction on a
  tube setting of its tube and cutoff, along a history of the tube with the step numbers of the
  run, for the numbers `P`, `M_c`, `O` and `Hc`.
* `ChainRunSetting.density`: the density `ϱ^h_n` of the run (`TubeSetting.historyDensity`).
* `ChainRunSetting.IsFlow`: the run is along a flow (`historyCoeff = 0`).
* `ChainRunSetting.TermField`: a field of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, at which
  its integrand does not vanish; `TermField.term`, `TermField.backgroundConfig`.

## Main statements

* `ChainRunSetting.isMinimalOrbit`: `thm:minimiser` holds at the numbers of the run data.

## Implementation notes

The numbers of `thm:minimiser`, `M_c`, `O` and the numbers `Hc` of `prop:history-regular`(ii) are
parameters, not data of the structure: the estimates along the run choose their constants after
them, as the Core does (they depend on `L`, `G` and these numbers), and a statement uniform over
chain runs with free numbers is not available.

The torus admits the step `k` (`TubeSetting.Admits`, the field `admits`): [WL] forms the densities
`ϱ^h_0, …, ϱ^h_k` on the tori which admit the step only (`def:construction`,
`sec:flow-coefficients`), and the Core's operation needs it (`RunFamily.IsWLRun.isOperationNumbers`
asks `thm:r-operation` there).  For the torus of the theorem it follows from the level and
`k ≤ K - j_q` (`TubeSetting.admits_of_add_stoppingIndex_le`, [WL] `lem:infinite-volume`).

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:construction`,
  `thm:inductive-step`, `sec:carried-complex`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ParameterConstants

variable {L : ℕ} (PC : ParameterConstants L) (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N]

/-- **A chain run of the construction on a tube setting** ([WL] `def:construction`,
`thm:inductive-step`, `app:constants`), for the setting `P` of the zero coupling, the block size
`M_c = L^{eMc}`, the numbers `O` of `lem:old-tests` and numbers `Hc` of `prop:history-regular`(ii):
a chain run `run` of a tube and a cutoff
`K` (`ChainRun`) and a tube setting of the tube and the cutoff whose torus admits the step `k`
(`TubeSetting.Admits`: [WL] forms the densities on such tori), such that

* the history of the run is a history of the tube (`Tube.IsHistory`) whose steps carry the numbers
  of the run (`RunData.IsStepNumbers`);
* the run data have the numbers `P.K` of `thm:minimiser`, the block size `M_c` and the numbers `O`
  (`RunData.HasPreCouplingNumbers`), so that `thm:minimiser` holds at their numbers
  (`isMinimalOrbit`);
* they have the hypotheses of Core `prop:history-regular`(i) (`TubeSetting.HasRegularHistories`)
  and those of Core `thm:r-operation` (`TubeSetting.IsOperationNumbers`), which
  `RunFamily.IsWLRun` gives on the tori which admit the step;
* they have the conditions on the numbers with which the stages of the operation have room
  (`TubeSetting.IsStageRoomNumbers`, Core `sec:constants`), which `RunFamily.IsWLRun` gives on every
  tube setting;
* they have the hypotheses of Core `prop:history-regular`(ii) with the numbers `Hc`
  (`TubeSetting.HasPlaquetteHistories`), which the construction records with `M_c` and `O`
  (`ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`).

These are the standing hypotheses of the statements along the run.  The run data of the
construction have the conditions on the numbers (`RunFamily.IsWLRun`, with one choice of `M_c` and
`O` in `PreCouplingConstants.eventually_exists_isWLRun`, and of `Hc` in
`PreCouplingConstants.eventually_hasPlaquetteHistories`); a chain run alone (`ChainRun`, through
`TubeSetting.IsRunData`) leaves the numbers of `thm:minimiser`, `O` and `Hc` free, and the
estimates along the run, whose constants are chosen after `P`, `M_c`, `O` and `Hc`, do not hold
uniformly over them. -/
structure ChainRunSetting (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) where
  /-- The tube. -/
  tube : Tube PC.toTubeClass
  /-- The cutoff. -/
  K : ℕ
  /-- The chain run of the tube and the cutoff. -/
  run : PC.ChainRun G tube K
  /-- The tube setting. -/
  setting : PC.TubeSetting
  /-- The tube setting is one of the tube and the cutoff. -/
  setting_eq : setting.tube = tube ∧ setting.K = K
  /-- The torus admits the step `k` ([WL] `sec:flow-coefficients`). -/
  admits : setting.Admits
  /-- The history of the run is a history of the tube. -/
  isHistory : setting.tube.IsHistory setting.K setting.k run.x
  /-- The steps of the history carry the numbers of the run. -/
  isStepNumbers : ∀ j < setting.k,
    (run.runData ⟨setting, setting_eq⟩).IsStepNumbers (setting.parameterSystem run.x).coupling j
  /-- The run data have the numbers of `thm:minimiser` of `P`, the block size `L^{eMc}` and the
  numbers `O` of `lem:old-tests`. -/
  hasPreCouplingNumbers : (run.runData ⟨setting, setting_eq⟩).HasPreCouplingNumbers P.K eMc O
  /-- Core `prop:history-regular`(i) holds at the numbers of the run data, and the run data satisfy
  its hypotheses. -/
  hasRegularHistories : setting.HasRegularHistories (run.runData ⟨setting, setting_eq⟩)
  /-- The run data have the hypotheses of Core `thm:r-operation` on the numbers. -/
  isOperationNumbers : setting.IsOperationNumbers (run.runData ⟨setting, setting_eq⟩)
  /-- The run data have the conditions on the numbers with which the stages of the operation have
  room (Core `sec:constants`, `eq:a-star`). -/
  isStageRoomNumbers : setting.IsStageRoomNumbers (run.runData ⟨setting, setting_eq⟩)
  /-- Core `prop:history-regular`(ii) holds with the numbers `Hc` at the numbers of the run data,
  and the run data satisfy its hypotheses with `Hc`. -/
  hasPlaquetteHistories : setting.HasPlaquetteHistories (run.runData ⟨setting, setting_eq⟩) Hc

namespace ChainRunSetting

variable {PC G} {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P eMc O Hc)

/-- The run data on the tube setting. -/
def runData : RunData Z.setting.cubeSystem G :=
  Z.run.runData ⟨Z.setting, Z.setting_eq⟩

/-- The tube of the setting is the tube of the run. -/
@[simp]
theorem setting_tube : Z.setting.tube = Z.tube :=
  Z.setting_eq.1

/-- The cutoff of the setting is the cutoff of the run. -/
@[simp]
theorem setting_K : Z.setting.K = Z.K :=
  Z.setting_eq.2

/-- The order `k` of the tube setting. -/
abbrev k : ℕ :=
  Z.setting.k

/-- The coupling `ḡ` of the tube. -/
abbrev gbar : ℝ :=
  Z.setting.tube.gbar

/-- The scales of the cube system of the tube setting. -/
abbrev scales : Scales :=
  Z.setting.cubeSystem.toScales

/-- The run data of the chain run on the tube setting are run data of the tube. -/
theorem isRunData : Z.setting.IsRunData Z.runData :=
  Z.run.isRunData ⟨Z.setting, Z.setting_eq⟩

/-- **`thm:minimiser` holds at the numbers of the run data** (`ZeroCouplingSetting.isMinimalOrbit`),
which are those of `P`. -/
theorem isMinimalOrbit : Z.runData.c.minimiser.IsMinimalOrbit Z.runData.c.hr Z.runData.c.hG :=
  Z.hasPreCouplingNumbers.transport (p := fun _ hr K _ _ ↦ K.IsMinimalOrbit hr Z.runData.c.hG)
    P.isMinimalOrbit

/-- `a^v_1` of the run data is that of `P`. -/
theorem a₁v_eq : Z.runData.c.a₁v = P.K.a₁v :=
  Z.hasPreCouplingNumbers.a₁v_eq

/-- The density `ϱ^h_n` of the run at the order `n ≤ k` (`TubeSetting.historyDensity`). -/
def density (n : ℕ) (hn : n ≤ Z.k) : Density Z.setting.cubeSystem G n :=
  Z.setting.historyDensity Z.runData Z.run.β Z.run.x n hn

/-- The run is along a flow: the coefficients `β` vanish along its history before the order `k`
(`TubeSetting.historyCoeff`). -/
def IsFlow : Prop :=
  ∀ j < Z.k, TubeSetting.historyCoeff Z.run.β Z.run.x j = 0

/-- **A field of the support of a term of `ϱ^h_n`** of the run, for a step `1 ≤ n ≤ k`: a term of
the density and a field at which its integrand does not vanish. -/
structure TermField where
  /-- The order of the density. -/
  n : ℕ
  /-- The order is at most `k`. -/
  n_le : n ≤ Z.k
  /-- The order is at least `1`. -/
  one_le : 1 ≤ n
  /-- The index of the term. -/
  i : (Z.density n n_le).Index
  /-- The field. -/
  y : ((Z.density n n_le).term i).Field
  /-- The integrand of the term does not vanish at the field. -/
  integrand_ne_zero : ((Z.density n n_le).term i).integrand y ≠ 0

namespace TermField

variable {Z} (z : Z.TermField)

/-- The term of the field. -/
def term : CoreTerm Z.setting.cubeSystem G z.n :=
  (Z.density z.n z.n_le).term z.i

/-- The background of the term at the field, on the torus. -/
def backgroundConfig : Config N Z.setting.cubeSystem.size :=
  z.term.backgroundConfig z.y

/-- The background of a field of the support on the torus is that of its term
(`CoreTerm.backgroundField`). -/
theorem backgroundConfig_eq : z.backgroundConfig = (z.term.backgroundField z.y).toConfig :=
  rfl

/-- The background of a term is a gauge field with values in `G`. -/
theorem isGField_backgroundConfig : LatticeKappa.IsGField G z.backgroundConfig :=
  z.term.isGField_backgroundConfig z.y

end TermField

end ChainRunSetting

end ParameterConstants

end WilsonLoop

end CoreLean
