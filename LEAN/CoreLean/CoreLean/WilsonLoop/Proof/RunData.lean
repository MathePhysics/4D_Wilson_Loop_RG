module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.ConstructionROperation
public import CoreLean.WilsonLoop.Core.MarkedOldComponents
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
/-!
# The run of the steps and the operations on a cube system

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:inductive`) forms its densities by the
recursion `ϱ_{n+1} = 𝐑 F_{n+1} T ϱ_n`: the step `T`, a factor `F_{n+1}` (`eq:history-factor` of
[WL], `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), and the `𝐑`-operation of the
order `n + 1`, the mean `𝔼_r` over the orientations (`def:r-operation`, `eq:joint-operation`).
This file defines the run of these operations on a cube system with given data (`RunData`), from any
density `ϱ₀` and for any coefficients of the factors, with the component forms and the marks of the
terms which it carries.  The densities of a history of a tube are `Proof/HistoryDensity.lean`.

## Main definitions

* `RunData`: the constants of the densities, the constants `δ̄_j` of `prop:history-regular`, the
  numbers `O` of `lem:old-tests` and `K_m` of the second threshold, the data of the `𝐑`-operation
  of every order and the smallness `s` of the box measures; `RunData.IsStepNumbers`: the numbers
  satisfy the Core's hypotheses of a step, which run data of a tube can do
  (`RunData.exists_isStepNumbers`, `Proof/HistoryRegularRun.lean`).
* `RunData.stepData`, `RunData.fresh`, `RunData.next`, `RunData.run`: the step data of the
  construction, `ϱ ↦ F T ϱ`, `ϱ ↦ 𝐑 F T ϱ` and its iteration; `RunData.HasROperationData`: the terms
  of `F T ϱ` have the integrals over the old fields of the components on which `𝐑` acts;
  `RunData.nextFactor`, `RunData.carriedFactor`: the factor carried along; `RunData.nextMul`: the
  operation on `F T(W ϱ)`.
* `RunData.nextForm`, `RunData.runForm`: the component forms of the terms of `𝐑 F T ϱ` and of the
  run (Core `def:density`(iv)), with which the steps and the operations of the run are made.
* `RunData.oldComponents`: the small and old components on which the operation of the run acts,
  (i)–(v) of `def:treated-components`; `RunData.nextMarks`, `RunData.runMarks`: the marks of the
  terms, from which the condition (iv) is read.

## Main statements

* `RunData.hasAveragedData_run`, `RunData.hasStageField_fresh`: the data of the terms of a run are
  averages off the domains (Core `def:successive-sequences`(ii)); `RunData.hasFreshTests_fresh`: the
  terms of `F T ϱ` are dominated by the tests of a fresh density (Core `lem:box-tests`).
* `RunData.hasHistorySupport_term_next`: the terms of `𝐑 F T ϱ` are carried by their history sets
  if those of `T ϱ` are (Core `lem:box-tests`).
* `RunData.stateLocal_nextForm`, `RunData.componentLocal_nextForm`: the state of the terms of the
  run is local in the forms which the run carries, on the fibres (ledger #877) and component by
  component.
* `RunData.IsStepNumbers.exists_isConstruction`,
  `RunData.IsStepNumbers.exists_isConstruction_initial`: the step data of the construction exist at
  a step whose numbers satisfy the Core's hypotheses; for `ϱ₀` with no hypothesis on its term, the
  support of the region `Ω₁ = ∅` being empty.
* `RunData.isConstruction_of_mem_stepData`, `RunData.IsStepNumbers.factorHyp`: the step data chosen
  by the run are of the construction, and carry bounded factors at a step with such numbers.
* `RunData.fresh_mulIntegrand`, `RunData.complexIntegral_nextMul`: the step and the operation with a
  factor carried along ([WL] `eq:carried-step`), as complex measures.

## Implementation notes

* **No step data.**  Where a density has no step data of the construction, the step gives the
  density without terms (`Density.stepOpt`), so that the run is defined for every density `ϱ₀` and
  all coefficients.  So does the operation drop a term without integrals over the old fields.
  Neither happens along the run of a history of a tube
  (`ParameterConstants.TubeSetting.exists_isConstruction_historyDensity`,
  `ParameterConstants.TubeSetting.hasROperationData_historyDensity`).
* **The first class is not summed.**  The terms of `RunData.next` are those of `𝐑ϱ` as
  `def:r-operation` writes it, one for every term of `ϱ` and all sets `𝒳₁ ⊆ 𝒳`, each with the first
  class integrated out.  The density which `thm:inductive` of the Core carries to the next order has
  fewer terms: the exponentiation (the proof of `thm:r-operation`(iii), (iv)) sums the terms with
  components of the first class into those with `𝒳₁ = ∅`.  The two are different families of terms
  of one measure.  The summed density is not formalised.  The bounds along the induction
  (`prop:summed-factors`, `lem:operation-seeds`(iii)) are for it.  See `Core/OldOperationMarks.lean`
  for the indices.

## References

* Core, `thm:inductive`, `thm:step-density`, `lem:step-term`, `lem:old-tests`, `def:r-operation`,
  `def:treated-components`, `eq:joint-operation`, `lem:r-integrals`.
* [WL] `def:construction`, `eq:history-factor`, `eq:carried-step`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The run of the operations -/

variable (C G) in
/-- **The data of a run of the construction on a cube system** (Core, `thm:inductive`; [WL]
`def:construction`): the constants of the densities, the constants `δ̄_j` of
`prop:history-regular`, the numbers `O` of `lem:old-tests` and the factor `K_m` of the second
threshold `ϑ_n / K_m` of `def:step-regions`(vi) (with which the step data are chosen,
`RunData.stepData`), and the condition `L ≥ 28` of the operation.  The data of the `𝐑`-operation
of every order (depth, width, thresholds `δ'_j`, `β`, `M₀`, `a_⋆`) and the smallness `s` of the box
measures are those of the constants (`DensityConstants.op`, `DensityConstants.boxSmallness`),
which the histories read (`def:history`(iii)(c)); `RunData.op` and `RunData.s` name them.  For
the run of a tube they are pinned by `ParameterConstants.TubeSetting.IsRunData`, and in the
construction of [WL] the smallness `s`, the numbers `M₀` and the constant `β` of the operation by
`RunData.HasCoreNumbers`. -/
structure RunData where
  /-- The constants of the densities. -/
  c : DensityConstants C G
  /-- The constants `δ̄_j` of `prop:history-regular`. -/
  δ : ℕ → ℝ
  /-- The numbers of `lem:old-tests`. -/
  O : OldTestsConstants
  /-- The factor `K_m` of the second threshold `ϑ_n / K_m` of `def:step-regions`(vi). -/
  Km : ℝ≥0∞
  /-- `L ≥ 28`, the condition of the operation on the blocking factor. -/
  hL : 28 ≤ C.L

namespace RunData

variable (𝔇 : RunData C G) {n : ℕ}

/-- The data of the `𝐑`-operation of the order `j`: those of the constants. -/
abbrev op (j : ℕ) : ROperationParams := 𝔇.c.op j

/-- The smallness `s` of the critical sets of the box measures: that of the constants. -/
abbrev s : ℝ := 𝔇.c.boxSmallness

/-- **The step data of the construction for a density** (Core, `lem:step-term`; [WL]
`def:construction`): step data with the numbers `O` and `K_m` of the run, the coupling `g_n`, the
supports `Label.stepSupport`, `ε̂ = max {ε_n, δ̄_n}` and the component forms `f` of the terms
(`Density.constructionStepData`), if there are any. -/
def stepData {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) : Option (ϱ.StepData 𝔇.c hk) :=
  ϱ.constructionStepData 𝔇.c hk 𝔇.O 𝔇.Km 𝔇.δ f

/-- **The step data of the run are of the construction** whenever there are any. -/
theorem exists_stepData_eq_some {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k}
    (h : ∃ σ : ϱ.StepData 𝔇.c hk, σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f) :
    ∃ σ : ϱ.StepData 𝔇.c hk, (σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f) ∧
      𝔇.stepData f hk = some σ :=
  Density.constructionStepData_eq_some h

/-- **The step data chosen by the run are of the construction**, with the numbers `O`, `K_m` and
`δ̄` of the run. -/
theorem isConstruction_of_mem_stepData {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k}
    {σ : ϱ.StepData 𝔇.c hk} (h : σ ∈ 𝔇.stepData f hk) :
    σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f :=
  Density.isConstruction_of_mem_constructionStepData h

/-- **The step data chosen by the run carry the given component forms** (Core `def:density`(iv);
`Density.StepData.IsConstruction.componentForm_eq`). -/
theorem componentForm_eq_of_mem_stepData {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk} (h : σ ∈ 𝔇.stepData f hk) (i : ϱ.Index) :
    σ.componentForm i = f i :=
  (𝔇.isConstruction_of_mem_stepData h).2.2.componentForm_eq i

/-- **The fresh density `F T ϱ`** of a step of the construction (Core, `thm:step-density`,
`thm:r-operation`: "the fresh density of the construction"; [WL] `eq:history-factor`): the step `T`
with the step data of the construction (`stepData`) and the factor `F` of the coefficient `a`
(`Density.mulFactor`, which reads the cut-off function `φ_{n+1}` of the new label,
`Density.historyFactor_term_step`). -/
abbrev fresh {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (a : ℝ) : Density C G (n + 1) :=
  (ϱ.stepOpt (𝔇.stepData f hk)).mulFactor a

/-- The component forms of the terms of `F T ϱ` (`Density.stepOptComponentForm`). -/
abbrev freshForm {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).ComponentForm :=
  Density.stepOptComponentForm a (𝔇.stepData f hk) i

/-- **The marks of the terms of `F T ϱ`** (Core, `def:local-density`): those of the terms of `ϱ` and
the marks of the step `n + 1` (`Density.stepOptIndex`). -/
abbrev freshMarks {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.fresh f hk a).TermMarks hk :=
  Density.stepOptIndex .historyMark 𝔥 a (𝔇.stepData f hk)

/-- **The small and old components of the terms of `F T ϱ`**, (i)–(v) of Core
`def:treated-components`, for the operation of the order `n + 1`; the condition (iv) is read from
the marks of the terms (`Density.markedOldComponents`).  For the densities of a run it is the
condition of the Core on the components which the earlier operations have left
(`RunData.mem_oldComponents_run_iff`, `Proof/RunMarks.lean`). -/
abbrev oldComponents {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.fresh f hk a).ComponentSets :=
  (𝔇.fresh f hk a).markedOldComponents .historyMark (𝔇.op (n + 1)).toOperationParams
    (𝔇.freshMarks f hk 𝔥 a)

/-- **The terms of `F T ϱ` have integrals over the old fields** of the components on which the
operation acts (`oldComponents`; Core, `thm:r-operation`(i), (v), `lem:stage-coordinates`), for the
operation of the order `n + 1` with the stages of the couplings of `ϱ`.  For the densities of a
history this is `ParameterConstants.TubeSetting.hasROperationData_historyDensity`
(`Proof/OperationData.lean`). -/
def HasROperationData {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Prop :=
  ∀ i, (𝔇.freshForm f hk a i).HasROperationData (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a i) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s

/-- The integrals over the old fields of the terms of `F T ϱ`, for the terms which have them
(`Density.constructionROperationData`). -/
abbrev nextData {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :=
  Density.constructionROperationData (𝔇.freshForm f hk a) (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a)
    𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s

/-- **One step of the construction, `ϱ ↦ 𝐑 F T ϱ`** (Core, `thm:inductive`; [WL] `thm:densities`,
`def:construction`): the operation of the order `n + 1` on the small and old components of the
terms of the fresh density `F T ϱ` (`fresh`, `oldComponents`), the mean `𝔼_r` over the orientations
with the old fields of the first class integrated out (`Density.constructionROperationOn`).  The
terms of `ϱ` have the marks `𝔥`, those of `𝐑 F T ϱ` the marks `nextMarks`.  The stages read the
couplings of the density, and the backgrounds are formed with the transport rule of the constants.

A term of `F T ϱ` without integrals over the old fields (`HasROperationData`) is dropped, so that
the step is defined for every density.  No term of the densities of a history is dropped
(`ParameterConstants.TubeSetting.hasROperationData_historyDensity`, Core `thm:r-operation`(i)). -/
def next {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Density C G (n + 1) :=
  Density.rCoreMeanOn (𝔇.nextData f hk 𝔥 a) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱

/-- **The marks of the terms of `𝐑 F T ϱ`** (Core, `lem:operation-gluing`): those of the terms of
`F T ϱ` and the marks of the operation (`Density.rCoreMeanOnIndex`). -/
def nextMarks {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.next f hk 𝔥 a).TermMarks hk :=
  Density.rCoreMeanOnIndex (𝔇.nextData f hk 𝔥 a) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱 .historyMark (𝔇.freshMarks f hk 𝔥 a)

/-- **The fresh density with given step data of the construction.** -/
theorem fresh_of_stepData_eq_some {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk}
    (hσ : 𝔇.stepData f hk = some σ) (a : ℝ) : 𝔇.fresh f hk a = (ϱ.step σ).mulFactor a := by
  rw [fresh, hσ, Density.stepOpt_some]

/-- `𝐑 F T ϱ` has the couplings of `ϱ`. -/
@[simp]
theorem couplings_next {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.next f hk 𝔥 a).couplings = ϱ.couplings := by
  simp [next, fresh]

/-- **For the coefficient `0` the factor is one** (Core, `thm:step-density`: `F_{n+1} T ϱ_n =
T ϱ_n` if `c_{n+1} = 0`; [WL]: "If `h` is a flow, the factor is one at every step"). -/
theorem fresh_zero {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) :
    𝔇.fresh f hk 0 = ϱ.stepOpt (𝔇.stepData f hk) :=
  Density.mulFactor_zero _

/-- The fresh density `F T ϱ` of a positive density is positive (`Density.isPositive_step`,
`Density.isPositive_mulFactor`); the density without terms is positive. -/
theorem isPositive_fresh {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (a : ℝ) :
    (𝔇.fresh f hk a).toDensityExpansion.IsPositive := by
  refine Density.isPositive_mulFactor ?_ a
  cases 𝔇.stepData f hk with
  | none => exact fun p ↦ p.elim
  | some σ => exact Density.isPositive_step σ h

/-- **`𝐑 F T ϱ` is positive for a positive `ϱ`** (Core, `thm:inductive`(i), "The positivity of the
terms"): the fresh density is (`isPositive_fresh`), and the operation keeps positivity
(`Density.isPositive_rCoreMeanOn`). -/
theorem isPositive_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.next f hk 𝔥 a).toDensityExpansion.IsPositive :=
  Density.isPositive_rCoreMeanOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _ (𝔇.isPositive_fresh h hk a)

/-- **The terms of `𝐑 F T ϱ` are carried by their history sets and the supports of their test
functions if those of `T ϱ` are** (Core, `thm:inductive`, `def:density`(iv), `lem:box-tests`): the
terms of `T ϱ` carry the tests of `lem:box-tests`, and the stages of the operation read the tests
of the constants (`Density.hasHistorySupport_term_rCoreMeanOn`).  This is the clause
`CoreTerm.StepTermHyp.hasHistorySupport` of the next step. -/
theorem hasHistorySupport_term_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ p, ((ϱ.stepOpt (𝔇.stepData f hk)).term p).HasHistorySupport 𝔇.c) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : ((𝔇.next f hk 𝔥 a).term p).HasHistorySupport 𝔇.c :=
  Density.hasHistorySupport_term_rCoreMeanOn (ϱ := 𝔇.fresh f hk a) (D := 𝔇.nextData f hk 𝔥 a)
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _)
    (fun i ↦ (h i).mulIntegrand _ (CoreTerm.measurable_historyFactor _ a))
    (fun i ↦ (Density.hasBoxTests_term_stepOpt _ _ i).mulFactor a) rfl p

/-- **The terms of `𝐑 F T ϱ` have averaged data if those of `ϱ` have** (Core, `lem:step-term`,
`thm:r-operation`(i); `CoreTerm.HasAveragedData`). -/
theorem hasAveragedData_term_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    ((𝔇.next f hk 𝔥 a).term p).HasAveragedData 𝔇.c.cubeTest.hr :=
  Density.hasAveragedData_term_rCoreMeanOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _
    (Density.hasAveragedData_term_mulFactor_stepOpt h _ _) p

/-- **The block field of the terms of `F T ϱ` is that of the last stage** near their small and old
components (Core, `def:successive-sequences`(ii), `def:density`(iv); `CoreTerm.HasStageField`), if
the data of the terms of `ϱ` are averages off the domains
(`CoreTerm.HasAveragedData.hasStageField`). -/
theorem hasStageField_fresh {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (P : ROperationParams)
    (g : ℕ → ℝ) (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).HasStageField P (𝔇.c.stageNumbers g) :=
  CoreTerm.HasAveragedData.hasStageField
    (Density.hasAveragedData_term_mulFactor_stepOpt h _ _ i) P

/-- **The terms of `F T ϱ` carry the tests of a fresh density** (Core, `lem:box-tests`, "`Φ` is
bounded"; `CoreTerm.HasFreshTests`) when the step carries bounded factors
and the densities of the components of the terms of `ϱ` are bounded
(`Density.hasFreshTests_term_stepOpt`): the factor `F` is bounded. -/
theorem hasFreshTests_fresh {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp) (hw : ∀ i, (f i).HasBoundedWeight) (a : ℝ)
    {P : OperationParams} (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).HasFreshTests 𝔇.c P :=
  (Density.hasFreshTests_term_stepOpt h
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hw i) P i).mulFactor a

/-- **The component forms of the terms of `𝐑 F T ϱ`** (Core `def:density`(iv), `thm:r-operation`(i),
(v)), from those of the terms of `ϱ`: the step, the factor and the operation make them
(`Density.stepOptComponentForm`, `Density.rCoreMeanFormOn`). -/
def nextForm {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    ((𝔇.next f hk 𝔥 a).term p).ComponentForm :=
  Density.rCoreMeanFormOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _ p

/-- **The state of the terms of `𝐑 F T ϱ` is local on the fibres** (Core `def:density`(iv),
`thm:r-operation`(i), (v)) if that of the terms of `ϱ` is: a new term of the step reads the old
state at the point `fibrePoint φ 1` of the fibre, and its data below the layer `n` are the old data
(`Density.stateLocal_stepOptComponentForm`); the operation keeps the property
(`Density.stateLocal_rCoreMeanFormOn`). -/
theorem stateLocal_nextForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hs : ∀ i, (f i).StateLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : (𝔇.nextForm f hk 𝔥 a p).StateLocal :=
  Density.stateLocal_rCoreMeanFormOn (Density.stateLocal_stepOptComponentForm a _
    fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hs i) p

/-- **The densities of the components of the terms of `𝐑 F T ϱ` are bounded**: they are all `1`
(`Density.rCoreMeanFormOn`, whose densities are those of `rComponentForm`). -/
theorem hasBoundedWeight_nextForm {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    (𝔇.nextForm f hk 𝔥 a p).HasBoundedWeight :=
  DensityTerm.ComponentForm.hasBoundedWeight_of_weight_le_one _ fun _ _ _ ↦ le_rfl

/-- **The state of the terms of `𝐑 F T ϱ` is local component by component** (Core
`def:density`(iv), `thm:r-operation`(i), (v)) if that of the terms of `ϱ` is. -/
theorem componentLocal_nextForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).ComponentLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : (𝔇.nextForm f hk 𝔥 a p).ComponentLocal :=
  Density.componentLocal_rCoreMeanFormOn (Density.componentLocal_stepOptComponentForm a _
    fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hf i) p

/-- **The factor which one step carries to the new terms** ([WL] `eq:carried-step`; Supplement
`S-prop:ensemble-operation`): the factor of the step (`Density.stepOptFactor`), unchanged by `F`,
which multiplies the terms of the density and of the numerator alike
(`Density.mulIntegrand_mulFactor`), then the factor of the operation
(`Density.rCoreMeanFactorOn`), a mean of the factor over the old fields. -/
def nextFactor {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (W : ∀ i, (ϱ.term i).Field → ℂ) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : ((𝔇.next f hk 𝔥 a).term p).Field → ℂ :=
  Density.rCoreMeanFactorOn (𝔇.nextData f hk 𝔥 a) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱
    (Density.stepOptFactor W (𝔇.stepData f hk)) p

theorem measurable_nextFactor {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (W : ∀ i, (ϱ.term i).Field → ℂ) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le)
    (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) : Measurable (𝔇.nextFactor f W hk 𝔥 a p) :=
  Density.measurable_rCoreMeanFactorOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _
    (Density.measurable_stepOptFactor W _) p

/-- **The factor which one step carries keeps its bound** ([WL] `prop:step-identity`,
`eq:carried-step`), for a positive density whose step data carry bounded factors
(`Density.StepData.FactorHyp`): it is an expectation of the factor
(`Density.norm_stepOptFactor_le`, `Density.norm_rCoreMeanFactorOn_le`). -/
theorem norm_nextFactor_le {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} (h : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) {W : ∀ i, (ϱ.term i).Field → ℂ} {B : ℝ}
    (hB : ∀ i x, ‖W i x‖ ≤ B) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index)
    (y : ((𝔇.next f hk 𝔥 a).term p).Field) :
    ‖𝔇.nextFactor f W hk 𝔥 a p y‖ ≤ B :=
  have hb := Density.norm_stepOptFactor_le _ h hpos hB p.1.1
  Density.norm_rCoreMeanFactorOn_le (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _ (𝔇.isPositive_fresh hpos hk a)
    ((norm_nonneg _).trans (hb ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))) hb y

/-- **The operation on `F T(W ϱ)`, with the data of `ϱ`** ([WL] `eq:numerator-integral`,
`eq:carried-step`): the density `F T(W ϱ)` is `F T ϱ` with the factor which the step carries
(`fresh_mulIntegrand`), and the operation on it is made with the integrals over the old fields of
the terms of `F T ϱ` and on their small and old components
(`Density.constructionROperationMulOn`). -/
def nextMul {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (W : ∀ i, (ϱ.term i).Field → ℂ) :
    Density C G (n + 1) :=
  Density.constructionROperationMulOn (𝔇.freshForm f hk a) (𝔇.op (n + 1))
    (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱 (Density.stepOptFactor W _)
    (Density.measurable_stepOptFactor W _)

/-- **`F T(W ϱ)` is `F T ϱ` with the factor which the step carries** ([WL] `eq:carried-step`;
`Density.step_mulIntegrand`, `Density.mulIntegrand_mulFactor`): the step of the density with the
factor `W` made with the step data of `ϱ`, for a positive density with bounded factors under the
hypotheses with which the step carries a factor (`Density.StepData.FactorHyp`). -/
theorem fresh_mulIntegrand {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk}
    (hσ : 𝔇.stepData f hk = some σ) (h : σ.FactorHyp) (hpos : ϱ.toDensityExpansion.IsPositive)
    {W : ∀ i, (ϱ.term i).Field → ℂ} (hW : ∀ i, Measurable (W i)) (hWb : ∀ i, ∃ B, ∀ x, ‖W i x‖ ≤ B)
    (a : ℝ) :
    ((ϱ.mulIntegrand W hW).step (σ.mulIntegrand W hW)).mulFactor a =
      (𝔇.fresh f hk a).mulIntegrand (Density.stepOptFactor W (𝔇.stepData f hk))
        (Density.measurable_stepOptFactor W _) := by
  rw [Density.step_mulIntegrand hW h hpos hWb, Density.mulIntegrand_mulFactor]
  have key : ∀ o : Option (ϱ.StepData 𝔇.c hk), o = some σ →
      ((ϱ.step σ).mulFactor a).mulIntegrand (Density.stepFactor W σ)
          (Density.measurable_stepFactor W σ) =
        ((ϱ.stepOpt o).mulFactor a).mulIntegrand (Density.stepOptFactor W o)
          (Density.measurable_stepOptFactor W o) := by
    rintro o rfl
    rfl
  exact key _ hσ

/-- **[WL] `eq:carried-step` with the factor and the operation: `𝐑 F T(W ϱ)` is `𝐑 F T ϱ` with the
carried factor, as complex measures**
(`Density.complexIntegral_constructionROperationMulOn_eq`), for a positive density `ϱ` such that the
terms of `F T ϱ` are terms of a fresh density (`Density.IsIntegratedOutSetting`).  That the density
on which the operation `nextMul` acts is `F T(W ϱ)` is `fresh_mulIntegrand`. -/
theorem complexIntegral_nextMul {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le} {a : ℝ}
    (hS : (𝔇.fresh f hk a).IsIntegratedOutSetting (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a)
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c)
    (hpos : ϱ.toDensityExpansion.IsPositive) (W : ∀ i, (ϱ.term i).Field → ℂ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : GField G (C.cellNum (n + 1)) → E) :
    (𝔇.nextMul f hk 𝔥 a W).complexIntegral F =
      ((𝔇.next f hk 𝔥 a).mulIntegrand (𝔇.nextFactor f W hk 𝔥 a)
        (𝔇.measurable_nextFactor f W hk 𝔥 a)).complexIntegral F :=
  Density.complexIntegral_constructionROperationMulOn_eq hS
    (𝔇.isPositive_fresh hpos hk a) _ F

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- **The densities of the run with the component forms and the marks of their terms**, from the
forms `f₀` of the terms of `ϱ₀` (Core, `thm:inductive`, `def:density`(iv), `def:local-density`; [WL]
`thm:densities`): `run`, `runForm` and `runMarks`.  The terms of `ϱ₀` have no marks, as there are no
pairs `(i, □)` with `1 ≤ i ≤ 0`. -/
def runWithForms : (n : ℕ) → (h : n ≤ C.k) →
    Σ ϱ : Density C G n, (∀ i, (ϱ.term i).ComponentForm) × ϱ.TermMarks h
  | 0, _ => ⟨ϱ₀, f₀, fun _ q ↦ q.1.elim0⟩
  | n + 1, h =>
    have r := runWithForms n (Nat.le_of_succ_le h)
    ⟨𝔇.next r.2.1 h r.2.2 (a n), 𝔇.nextForm r.2.1 h r.2.2 (a n), 𝔇.nextMarks r.2.1 h r.2.2 (a n)⟩

/-- **The densities of the run**, `ϱ_0 = ϱ₀` and `ϱ_{n+1} = 𝐑 F_{n+1} T ϱ_n` (`next`) with the
coefficient `a n` of the factor of the step `n + 1`, for the orders `n ≤ k` of the cube system
(Core, `thm:inductive`; [WL] `thm:densities`).  The step data and the integrals over the old fields
of every step are those for the component forms `runForm`, and the operation of every step acts on
the small and old components of the terms with the marks `runMarks`.
The forms `f₀` of the terms of `ϱ₀` are the argument, and `ϱ₀` is implicit in them. -/
def run (n : ℕ) (h : n ≤ C.k) : Density C G n :=
  (𝔇.runWithForms f₀ a n h).1

/-- **The component forms of the terms of the run** (Core, `def:density`(iv): the form of the
measure of a term is made by the operations of the construction, `def:step-operation`,
`def:r-operation`): those of `ϱ₀`, and at each step the forms `nextForm`. -/
def runForm (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index) :
    ((𝔇.run f₀ a n h).term i).ComponentForm :=
  (𝔇.runWithForms f₀ a n h).2.1 i

/-- **The marks of the terms of the run** (Core, `def:local-density`, `prop:operation-locality`):
those which the steps and the operations of the run have made (`nextMarks`). -/
def runMarks (n : ℕ) (h : n ≤ C.k) : (𝔇.run f₀ a n h).TermMarks h :=
  (𝔇.runWithForms f₀ a n h).2.2

@[simp]
theorem run_zero (h : 0 ≤ C.k) : 𝔇.run f₀ a 0 h = ϱ₀ :=
  rfl

theorem run_succ (n : ℕ) (h : n + 1 ≤ C.k) :
    𝔇.run f₀ a (n + 1) h = 𝔇.next (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
      (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n) :=
  rfl

theorem runForm_zero (h : 0 ≤ C.k) : 𝔇.runForm f₀ a 0 h = f₀ :=
  rfl

theorem runForm_succ (n : ℕ) (h : n + 1 ≤ C.k) :
    𝔇.runForm f₀ a (n + 1) h = 𝔇.nextForm (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
      (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n) :=
  rfl

theorem runMarks_succ (n : ℕ) (h : n + 1 ≤ C.k) :
    𝔇.runMarks f₀ a (n + 1) h = 𝔇.nextMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
      (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n) :=
  rfl

/-- **The state of the terms of the run is local on the fibres** if that of the terms of `ϱ₀` is
(`stateLocal_nextForm`). -/
theorem stateLocal_runForm (h₀ : ∀ i, (f₀ i).StateLocal) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index), (𝔇.runForm f₀ a n h i).StateLocal
  | 0, _ => h₀
  | n + 1, h => 𝔇.stateLocal_nextForm (stateLocal_runForm h₀ n (Nat.le_of_succ_le h)) h _ (a n)

/-- **The densities of the components of the terms of the run are bounded** if those of the terms
of `ϱ₀` are: the later ones are all `1` (`hasBoundedWeight_nextForm`). -/
theorem hasBoundedWeight_runForm (h₀ : ∀ i, (f₀ i).HasBoundedWeight) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index), (𝔇.runForm f₀ a n h i).HasBoundedWeight
  | 0, _ => h₀
  | n + 1, h => 𝔇.hasBoundedWeight_nextForm _ h _ (a n)

/-- **The state of the terms of the run is local component by component** if that of the terms of
`ϱ₀` is (`componentLocal_nextForm`). -/
theorem componentLocal_runForm (h₀ : ∀ i, (f₀ i).ComponentLocal) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index), (𝔇.runForm f₀ a n h i).ComponentLocal
  | 0, _ => h₀
  | n + 1, h => 𝔇.componentLocal_nextForm (componentLocal_runForm h₀ n (Nat.le_of_succ_le h)) h _ _

/-- The densities of the run have the couplings of `ϱ₀`. -/
@[simp]
theorem couplings_run : ∀ (n : ℕ) (h : n ≤ C.k), (𝔇.run f₀ a n h).couplings = ϱ₀.couplings
  | 0, _ => rfl
  | n + 1, h => by rw [run_succ, couplings_next, couplings_run]

/-- **The densities of the run are positive** if `ϱ₀` is (`isPositive_next`). -/
theorem isPositive_run (h₀ : ϱ₀.toDensityExpansion.IsPositive) :
    ∀ (n : ℕ) (h : n ≤ C.k), (𝔇.run f₀ a n h).toDensityExpansion.IsPositive
  | 0, _ => h₀
  | n + 1, h => 𝔇.isPositive_next (isPositive_run h₀ n (Nat.le_of_succ_le h)) h _ (a n)

/-- **The terms of the densities of a run have averaged data** (Core, `lem:step-term`,
`thm:r-operation`(i); `CoreTerm.HasAveragedData`) if those of `ϱ₀` have. -/
theorem hasAveragedData_run (h₀ : ∀ i, (ϱ₀.term i).HasAveragedData 𝔇.c.cubeTest.hr) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      ((𝔇.run f₀ a n h).term i).HasAveragedData 𝔇.c.cubeTest.hr
  | 0, _ => h₀
  | n + 1, h => 𝔇.hasAveragedData_term_next (hasAveragedData_run h₀ n (Nat.le_of_succ_le h)) _

/-- **The factor carried along the run**, from the factor `W₀` on the terms of `ϱ₀`
(`nextFactor` at every step), with its measurability. -/
def carriedFactor (W₀ : ∀ i, (ϱ₀.term i).Field → ℂ) (hW₀ : ∀ i, Measurable (W₀ i)) :
    (n : ℕ) → (h : n ≤ C.k) →
      {W : ∀ i, ((𝔇.run f₀ a n h).term i).Field → ℂ // ∀ i, Measurable (W i)}
  | 0, _ => ⟨W₀, hW₀⟩
  | n + 1, h =>
    ⟨𝔇.nextFactor _ (carriedFactor W₀ hW₀ n (Nat.le_of_succ_le h)).1 h _ (a n),
      𝔇.measurable_nextFactor _ _ h _ (a n)⟩

/-- **The numbers of a step of the run satisfy the Core's hypotheses** (Core, `thm:step-identity`,
`lem:old-tests`, `lem:step-term`, `prop:boundary-change`; the hypotheses on the numbers of
`Density.StepData.exists_isConstruction` and of `CoreTerm.StepTermHyp` at the order `n` with the
coupling `g n` and `ε̂ = max {ε_n, δ̄_n}`): the setting of `thm:minimiser`, the hypotheses of
`thm:step-identity` at `g_n`, `ε̂ ≤ c₈`, the tail bound, the mean transports, the numbers of
`prop:boundary-change`, `ϑ_n ≤ (π/2) C₁₂ ε_n`, and the smallness of `ε' = 2 L² (1 + κ_s) ε̂` for
the reference families of `thm:fluctuation-coordinates`.  The Core and [WL]
(`prop:construction-admissible`, `prop:coefficients`) assert them for the constants of the
construction and `γ` small.  For run data of the tubes whose numbers are chosen before `γ` and
satisfy the inequalities between them, the conditions which `γ` has to meet hold for all small `γ`
(`PreCouplingConstants.eventually_isStepNumbers`, `Proof/StepNumbers.lean`), and `runData` below
forms run data with such numbers (`PreCouplingConstants.eventually_isStepNumbers_runData`,
`Proof/RunDataExist.lean`). -/
structure IsStepNumbers (g : ℕ → ℝ) (n : ℕ) : Prop where
  /-- The setting of `thm:minimiser`. -/
  minimiserSetting : 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc
  /-- The hypotheses of `thm:step-identity` at `g_n`. -/
  stepIdentityHyp : ∃ a₈, 𝔇.c.historyTests.StepIdentityHyp 𝔇.O n (g n) a₈
  /-- `ε̂ ≤ c₈`. -/
  le_c₈ : max (𝔇.c.ε n).toReal (𝔇.δ n) ≤ 𝔇.O.c₈
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`. -/
  tail_le : ENNReal.ofReal (𝔇.O.tailBound C (n + 1) * max (𝔇.c.ε n).toReal (𝔇.δ n)) ≤
    𝔇.c.historyTests.ϑ n
  /-- The tests use the mean transports. -/
  usesMeanTransports : 𝔇.c.historyTests.UsesMeanTransports
  /-- The numbers of `prop:boundary-change`. -/
  boundaryChange : ∃ B : BoundaryChangeConstants,
    𝔇.c.minimiser.IsBoundaryChangeConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O B ∧
      𝔇.c.historyTests.BoundaryChangeNumbers B 𝔇.O n (max (𝔇.c.ε n).toReal (𝔇.δ n))
  /-- `ϑ_n ≤ (π/2) C₁₂ ε_n`. -/
  ϑ_le : 𝔇.c.historyTests.ϑ n ≤ ENNReal.ofReal (𝔇.c.historyTests.stepRadius 𝔇.O n)
  /-- `ε' = 2 L² (1 + κ_s) ε̂` is small for the reference families of
  `thm:fluctuation-coordinates` (`MinimiserConstants.IsStepReferenceConstant`). -/
  referenceFamily : ∃ c, 𝔇.c.minimiser.IsStepReferenceConstant 𝔇.c.hr 𝔇.c.hG c ∧
    𝔇.c.historyTests.newDataConstant (max (𝔇.c.ε n).toReal (𝔇.δ n)) ≤ c

/-- **The densities of the boxes of the operation of the order `m` are bounded** (Core,
`prop:box-denominator`, `eq:box-density`; `Label.HasBoxDensityBound`), for the stages of the
couplings `g`, at every label, every isometry of every box and every set of small and old
components.  For run data of a tube with the numbers of the operation this is
`ParameterConstants.TubeSetting.IsOperationNumbers.hasBoxDensityBounds`. -/
def HasBoxDensityBounds (g : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ (ℓ : Label C m) (R : Finset (C.pi m ℓ.ord_le).Idx → SignedPerm (Fin 4))
    (𝒳 : Finset (Finset (C.pi m ℓ.ord_le).Idx)),
    (∀ X ∈ 𝒳, ℓ.IsSmallOld (𝔇.op m).toOperationParams X) →
      ∃ k, ℓ.HasBoxDensityBound (𝔇.op m) (𝔇.c.stageNumbers g) R 𝔇.s 𝒳 k

variable {𝔇} in
/-- **The step data of the run carry a bounded factor at a step whose numbers satisfy the Core's
hypotheses** (`Density.StepData.FactorHyp`), if `Φ` is bounded on every term: the numbers of
`prop:boundary-change` and `ϑ_n ≤ (π/2) C₁₂ ε_n` are those of the run (`IsStepNumbers`), with
`ε̂ = max {ε_n, δ̄_n}` and the supports `W(Ω_{n+1}) ⊇ Λ_n ∩ Ω₁^∼` of the step data of the
construction (`isConstruction_of_mem_stepData`, `IsConstruction.containsBoundaryHull`).  No
regularity of the data is asked, so this holds at the order `0` as well. -/
theorem IsStepNumbers.factorHyp {g : ℕ → ℝ} (hnum : 𝔇.IsStepNumbers g n) {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk}
    (hσ : σ ∈ 𝔇.stepData f hk)
    (hb : ∀ i, ∃ M, ∀ x, ‖(ϱ.term i).reducedIntegrand 𝔇.c x‖ ≤ M) : σ.FactorHyp := by
  obtain ⟨hO, -, hc⟩ := 𝔇.isConstruction_of_mem_stepData hσ
  obtain ⟨B, hB, hN⟩ := hnum.boundaryChange
  intro i
  refine ⟨hb i, ⟨B, hO ▸ hB, ?_⟩,
    hc.containsBoundaryHull i,
    hO ▸ hnum.ϑ_le⟩
  rw [hc.ε_eq i]
  exact hO ▸ hN

variable {𝔇} in
/-- **The step data of the construction exist at a step whose numbers satisfy the Core's
hypotheses** (`IsStepNumbers`; `Density.StepData.exists_isConstruction`), at every order `n`, for a
density with the coupling `g_n`, any component forms `f` of its terms, and numbers `O` of
`lem:old-tests` and `K_m ≥ 1`.  The reference families of
`thm:fluctuation-coordinates` are those of the case of a step
(`MinimiserConstants.IsStepReferenceConstant`), for `ε' = 2 L² (1 + κ_s) ε̂` small
(`IsStepNumbers.referenceFamily`), on the supports `W(Ω_{n+1})` of the sequences of the steps
(`Label.exists_support_stepSeq_eq_stepSupport`). -/
theorem IsStepNumbers.exists_isConstruction {g : ℕ → ℝ} (hnum : 𝔇.IsStepNumbers g n)
    (hO : 𝔇.c.minimiser.IsOldTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O) (hKm : 1 ≤ 𝔇.Km)
    (hk : n < C.k) {ϱ : Density C G n} (hg : ϱ.couplings.coupling n = g n)
    (f : ∀ i, (ϱ.term i).ComponentForm) :
    ∃ σ : ϱ.StepData 𝔇.c hk, σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f := by
  obtain ⟨a₈, hyp⟩ := hnum.stepIdentityHyp
  rw [← hg] at hyp
  exact Density.StepData.exists_isConstruction _ _ hk f 𝔇.O hKm 𝔇.δ hnum.minimiserSetting hO hyp
    hnum.le_c₈ hnum.tail_le hnum.usesMeanTransports fun i V _ Ω _ ↦ by
      obtain ⟨c, hc, hε⟩ := hnum.referenceFamily
      obtain ⟨W, hW⟩ := (ϱ.term i).label.exists_support_stepSeq_eq_stepSupport 𝔇.c
        hyp.numbers.lt_eight_mul_L_mul_R Ω
      rw [← hW]
      exact hc _ hnum.minimiserSetting hnum.usesMeanTransports _ _ Ω W V _ hε

variable {𝔇} in
/-- **The step data of the construction exist for `ϱ₀`, with the empty support at the region
`Ω₁ = ∅`** (Core, `lem:step-term` at `n = 0`): at the order `0` the hypotheses are the numbers of
the step only.  The empty set is a region `Ω₁` of the step
(`Label.empty_mem_newRegions`), that of the fields none of whose tests need pass; the setting, its
support and its reference families exist for it as for every region, and its support is empty, as
for all such step data (`Density.StepData.IsConstruction.support_eq_empty`). Thus the hypotheses of
`thm:step-identity` can be met at `n = 0`, even at the region which carries the fields `V₀` with
no regular plaquette. -/
theorem IsStepNumbers.exists_isConstruction_initial {g : ℕ → ℝ} (hnum : 𝔇.IsStepNumbers g 0)
    (hO : 𝔇.c.minimiser.IsOldTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O) (hKm : 1 ≤ 𝔇.Km)
    (hk : 0 < C.k) :
    ∃ σ : (Density.initial g).StepData 𝔇.c hk,
      (σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ (Density.initialForm g)) ∧
        ∀ i, ((σ.setting i).W ⟨∅, Label.empty_mem_newRegions _ hk⟩).sites = ∅ := by
  obtain ⟨σ, hσ⟩ := hnum.exists_isConstruction hO hKm hk (ϱ := Density.initial g) rfl
    (Density.initialForm g)
  exact ⟨σ, hσ, fun i ↦ hσ.2.2.support_eq_empty i rfl⟩

end RunData

end WilsonLoop

end CoreLean
