module

public import CoreLean.WilsonLoop.Proof.DensityWithFluct

/-!
# Recording the outer fields of a step — [WL] `def:construction`

## Main definitions

* `RunData.recordedFresh` records the new outer variable before the operation.
* `RunData.recordedNext` restricts the record after the operation to the outer bonds of
  the resulting label. `RunData.recordedRun` iterates this step with its forms and marks.

## Main statements

`RunData.toDensityExpansion_recordedFresh` identifies the fresh expansion before and after
recording. The operation that follows reads the record in the tests of the stages.
`RunData.fluct_recordedNext_eq_zero_of_relic` gives vanishing through each relic's order.
`RunData.fluct_recordedRun_eq_zero` gives vanishing on terms without large fields.

## Implementation notes

The step uses `CoreTerm.stepFluct` on the fields of `Density.stepOpt`. We keep the
component forms of the terms before recording. Their splitting groups the old fields and the new
outer variables by component. The cut is made only after integrating out the first class.

## References

* Core `lem:step-term`, `def:preparatory-tests`(iv), `thm:r-operation`(i)–(v).
* [WL] `def:construction`, `eq:history-factor`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}
variable [CompactSpace G.carrier] [NeZero N]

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

variable (𝔇 : RunData C G)

/-- The data of the `𝐑`-operation of the order `j`: those of the constants. -/
abbrev op (j : ℕ) : ROperationParams := 𝔇.c.op j

/-- The smallness `s` of the critical sets of the box measures: that of the constants. -/
abbrev s : ℝ := 𝔇.c.boxSmallness

/-- **The step data of the construction for a density** (Core, `lem:step-term`; [WL]
`def:construction`): step data with the numbers `O` and `K_m` of the run, the coupling `g_n`, the
supports `Label.stepSupport`, `ε̂ = max {ε_n, δ̄_n}` and the component forms `f` of the terms
(`Density.constructionStepData`), if there are any. -/
def stepData {n : ℕ} {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) : Option (ϱ.StepData 𝔇.c hk) :=
  ϱ.constructionStepData 𝔇.c hk 𝔇.O 𝔇.Km 𝔇.δ f

/-- **The step data chosen by the run are of the construction**, with the numbers `O`, `K_m` and
`δ̄` of the run. -/
theorem isConstruction_of_mem_stepData {n : ℕ} {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k}
    {σ : ϱ.StepData 𝔇.c hk} (h : σ ∈ 𝔇.stepData f hk) :
    σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f :=
  Density.isConstruction_of_mem_constructionStepData h

/-- **The step data chosen by the run carry the given component forms** (Core `def:density`(iv);
`Density.StepData.IsConstruction.componentForm_eq`). -/
theorem componentForm_eq_of_mem_stepData {n : ℕ} {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk} (h : σ ∈ 𝔇.stepData f hk) (i : ϱ.Index) :
    σ.componentForm i = f i :=
  (𝔇.isConstruction_of_mem_stepData h).2.2.componentForm_eq i

variable {ϱ : Density C G n}

/-- **The fresh density `F T ϱ`** of a step of the construction (Core, `thm:step-density`,
`thm:r-operation`: "the fresh density of the construction"; [WL] `eq:history-factor`): the step `T`
with the step data of the construction (`stepData`) and the factor `F` of the coefficient `a`
(`Density.mulFactor`, which reads the cut-off function `φ_{n+1}` of the new label,
`Density.historyFactor_term_step`). Record the outer fields before the operation. -/
abbrev fresh {n : ℕ} {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (a : ℝ) : Density C G (n + 1) :=
  (ϱ.stepOptWithFluct (𝔇.stepData f hk)).mulFactor a

/-- The outer fields on the fresh terms of the run, before Core `def:r-operation`. -/
def freshReading (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size) :
    ∀ p, ((𝔇.fresh f hk a).term p).Field → ScaleForms N C.size :=
  Density.stepOptReading A (𝔇.stepData f hk)

/-- Fresh density of Core `lem:step-term` with its outer variable recorded before the tests. -/
def recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ) :
    Density C G (n + 1) :=
  𝔇.fresh f hk a

/-- The record available to Core `def:preparatory-tests`(iv) is the fresh reading
with the old terms' own fluctuation fields. -/
theorem fluct_recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (p : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term p).fluct =
      𝔇.freshReading f hk a (fun i ↦ (ϱ.term i).fluct) p :=
  congrFun (Density.stepOptReading_eq_stepOptFluct (𝔇.stepData f hk)).symm p

/-- The expansion of Core `lem:step-term` is unchanged before the operation. -/
theorem toDensityExpansion_recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (a : ℝ) : (𝔇.recordedFresh f hk a).toDensityExpansion =
      ((ϱ.stepOpt (𝔇.stepData f hk)).mulFactor a).toDensityExpansion :=
  rfl

/-- Recording in Core `lem:step-term` preserves positivity of the fresh expansion. -/
theorem isPositive_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (a : ℝ) :
    (𝔇.recordedFresh f hk a).toDensityExpansion.IsPositive := by
  rw [toDensityExpansion_recordedFresh]
  refine Density.isPositive_mulFactor ?_ a
  cases 𝔇.stepData f hk with
  | none => exact fun p ↦ p.elim
  | some σ => exact Density.isPositive_step σ h

/-- With coefficient zero, [WL] `eq:history-factor` leaves just the recorded step. -/
theorem recordedFresh_zero (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) :
    𝔇.recordedFresh f hk 0 = (ϱ.stepOpt (𝔇.stepData f hk)).withFluct
      (ϱ.stepOptFluct (𝔇.stepData f hk)) (Density.measurable_stepOptFluct _) :=
  Density.mulFactor_zero (ϱ.stepOptWithFluct (𝔇.stepData f hk))

/-- Recording the outer variable of Core `lem:step-term` preserves the averaged data
of the step, including the field on the last layer. -/
theorem hasAveragedData_term_fresh {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).HasAveragedData 𝔇.c.cubeTest.hr :=
  (Density.hasAveragedData_term_mulFactor_stepOpt h a (𝔇.stepData f hk) i).withFluct
    (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)

/-- The last stage reads the averaged data of Core `lem:step-term`. -/
theorem hasStageField_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (P : ROperationParams)
    (g : ℕ → ℝ) (i : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term i).HasStageField P (𝔇.c.stageNumbers g) :=
  (𝔇.hasAveragedData_term_fresh (f := f) (hk := hk) h a i).hasStageField P

/-- The fresh tests of Core `lem:box-tests` still bound the integrand after recording. -/
theorem hasFreshTests_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp) (hw : ∀ i, (f i).HasBoundedWeight) (a : ℝ)
    {P : OperationParams} (i : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term i).HasFreshTests 𝔇.c P :=
  ((Density.hasFreshTests_term_stepOpt h
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hw i) P i).mulFactor a).withFluct
    (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)

/-- Component forms of Core `lem:step-term` with the original split. -/
def recordedFreshForm (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ) :
    ∀ i, ((𝔇.recordedFresh f hk a).term i).ComponentForm :=
  Density.stepOptComponentForm a (𝔇.stepData f hk)

/-- Marks of the fresh density for the choices in Core `thm:r-operation`. -/
def recordedFreshMarks (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le)
    (a : ℝ) : (𝔇.recordedFresh f hk a).TermMarks hk :=
  Density.stepOptIndex .historyMark 𝔥 a (𝔇.stepData f hk)

/-- Fibre locality survives recording the outer variable of Core `lem:step-term`. -/
theorem stateLocal_recordedFreshForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hs : ∀ i, (f i).StateLocal) (hk : n < C.k) (a : ℝ)
    (p : (𝔇.recordedFresh f hk a).Index) : (𝔇.recordedFreshForm f hk a p).StateLocal :=
  (Density.stateLocal_stepOptComponentForm a (𝔇.stepData f hk)
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hs i) p).withFluct
    (Density.measurable_stepOptFluct _ p)
    (Density.stepOptFluct_eq_of_split_eq a _ p)

/-- The recorded fresh terms are local as required by Core `def:preparatory-tests`(iv). -/
theorem componentLocal_recordedFreshForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).ComponentLocal) (hk : n < C.k) (a : ℝ)
    (p : (𝔇.recordedFresh f hk a).Index) : (𝔇.recordedFreshForm f hk a p).ComponentLocal := by
  have h : ∀ σ ∈ 𝔇.stepData f hk, ∀ i, (σ.componentForm i).ComponentLocal :=
    fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hf i
  exact (Density.componentLocal_stepOptComponentForm a _ h p).withFluct
    (Density.measurable_stepOptFluct _ p)
    (Density.stepOptFluct_eq_of_agreeAt a _ h p)

/-- Small and old components selected by the marks for Core `thm:r-operation`. -/
abbrev recordedOldComponents (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.recordedFresh f hk a).ComponentSets :=
  (𝔇.recordedFresh f hk a).markedOldComponents .historyMark (𝔇.op (n + 1)).toOperationParams
    (𝔇.recordedFreshMarks f hk 𝔥 a)

/-- Integrals of Core `thm:r-operation`(v). Only indices whose recorded fresh terms have
construction data (`HasROperationData`) are kept. The change-of-variables clause tests
`operationGaugeFactor`, which reads the recorded `outerVariables` through `Label.stageOuterTest`
(Core `def:preparatory-tests`(iv)), so the index set need not be that of the operation on the
step before recording. For a history `TubeSetting.hasROperationData_historyDensity` gives the data
at every fresh term (Core `thm:r-operation`(i)), for the numbers
`TubeSetting.IsStageRoomNumbers`. -/
abbrev recordedNextData (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :=
  Density.constructionROperationData (𝔇.recordedFreshForm f hk a) (𝔇.op (n + 1))
    (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s

/-- Orientation average in Core `thm:r-operation` on the recorded fresh density. -/
def recordedOperation (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Density C G (n + 1) :=
  Density.rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱

/-- One step of [WL] `def:construction`, cutting to the new outer bonds after the
operation of Core `thm:r-operation`(v). The operation keeps precisely the fresh terms
with construction data. For a history see `TubeSetting.hasROperationData_historyDensity`. -/
def recordedNext (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Density C G (n + 1) :=
  (𝔇.recordedOperation f hk 𝔥 a).cutOuter

/-- Core `thm:r-operation`(v) leaves the fresh reading at the base point on the
surviving outer bonds. This is the same cut as in `RunData.nextReading`, with the base
point and label taken from the operation on the recorded terms. -/
theorem fluct_recordedNext (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index) (y) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).fluct y =
      ((𝔇.recordedNext f hk 𝔥 a).term p).label.outerFluct
        (𝔇.freshReading f hk a (fun i ↦ (ϱ.term i).fluct) p.1.1
          ((𝔇.recordedNextData f hk 𝔥 a p.1).basePoint y)) := by
  refine ((𝔇.recordedOperation f hk 𝔥 a).fluct_term_cutOuter p y).trans ?_
  refine congrArg ((𝔇.recordedNext f hk 𝔥 a).term p).label.outerFluct ?_
  exact ((𝔇.recordedNextData f hk 𝔥 a p.1).fluct_rCoreTerm 𝔇.hL _ _ 𝔇.s 𝔇.c 𝔇.c.𝔱
    p.2.2.choice y).trans (congrFun (𝔇.fluct_recordedFresh f hk a p.1.1) _)

/-- On a bond meeting a relic of the new label, the recorded term has no fluctuation
through the relic's order (Core `thm:r-operation`(v), [WL] `sec:old-regions`). -/
theorem fluct_recordedNext_eq_zero_of_relic (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ((𝔇.recordedNext f hk 𝔥 a).term p).label.relics)
    {i : ℕ} (hi : i ≤ r.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2) (y) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).fluct y i μ x = 0 := by
  rw [𝔇.fluct_recordedNext]
  exact ((𝔇.recordedNext f hk 𝔥 a).term p).formation.outerFluct_eq_zero_of_relic _ hr hi hx

/-- Component forms after the operation of Core `thm:r-operation`(v) and the cut. -/
def recordedNextForm (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : ∀ p, ((𝔇.recordedNext f hk 𝔥 a).term p).ComponentForm :=
  Density.rCoreMeanFormOn (𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱

/-- Marks after the choices of Core `thm:r-operation`. -/
def recordedNextMarks (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.recordedNext f hk 𝔥 a).TermMarks hk :=
  Density.rCoreMeanOnIndex (𝔇.recordedNextData f hk 𝔥 a) (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱 .historyMark
    (𝔇.recordedFreshMarks f hk 𝔥 a)

/-- The couplings of [WL] `def:construction` are unchanged by a recorded step. -/
@[simp]
theorem couplings_recordedNext (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.recordedNext f hk 𝔥 a).couplings = ϱ.couplings :=
  (𝔇.recordedOperation f hk 𝔥 a).couplings_cutOuter.trans (ϱ.couplings_stepOpt (𝔇.stepData f hk))

/-- Positivity is preserved by the recorded step and Core `thm:r-operation`. -/
theorem isPositive_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.recordedNext f hk 𝔥 a).toDensityExpansion.IsPositive := by
  rw [recordedNext, Density.toDensityExpansion_cutOuter]
  exact Density.isPositive_rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) _ _ _ _ _ _
    (𝔇.isPositive_recordedFresh h hk a)

/-- History support of the step terms passes through Core `thm:r-operation` and the cut. -/
theorem hasHistorySupport_term_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ p, ((ϱ.stepOpt (𝔇.stepData f hk)).term p).HasHistorySupport 𝔇.c) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).HasHistorySupport 𝔇.c :=
  (Density.hasHistorySupport_term_rCoreMeanOn (ϱ := 𝔇.recordedFresh f hk a)
    (D := 𝔇.recordedNextData f hk 𝔥 a)
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _)
    (fun i ↦ ((h i).mulIntegrand _ (CoreTerm.measurable_historyFactor _ a)).withFluct
      (Density.measurable_stepOptFluct (𝔇.stepData f hk) i))
    (fun i ↦ (Density.hasBoxTests_term_stepOpt _ _ i).mulFactor a) rfl p).cutOuter

/-- Averaged data are preserved through Core `lem:step-term` and `thm:r-operation`. -/
theorem hasAveragedData_term_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).HasAveragedData 𝔇.c.cubeTest.hr :=
  (Density.hasAveragedData_term_rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) _ _ _ _ _ _
    (𝔇.hasAveragedData_term_fresh (f := f) (hk := hk) h a) p).cutOuter

/-- Fibre locality is preserved through Core `thm:r-operation`(v) and the cut. -/
theorem stateLocal_recordedNextForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hs : ∀ i, (f i).StateLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) : (𝔇.recordedNextForm f hk 𝔥 a p).StateLocal :=
  (Density.stateLocal_rCoreMeanFormOn (D := 𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.stateLocal_recordedFreshForm hs hk a) p).cutOuter

/-- Component locality is preserved through Core `thm:r-operation`(v) and the cut. -/
theorem componentLocal_recordedNextForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).ComponentLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    (𝔇.recordedNextForm f hk 𝔥 a p).ComponentLocal :=
  (Density.componentLocal_rCoreMeanFormOn (D := 𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.componentLocal_recordedFreshForm hf hk a) p).cutOuter

/-- The component weights after Core `thm:r-operation` are bounded. -/
theorem hasBoundedWeight_recordedNextForm (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    (𝔇.recordedNextForm f hk 𝔥 a p).HasBoundedWeight :=
  DensityTerm.ComponentForm.hasBoundedWeight_of_weight_le_one fun _ _ _ ↦ le_rfl

/-- After Core `thm:r-operation` a label without large fields has no outer bonds. -/
theorem fluct_recordedNext_eq_zero (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index)
    (hp : ((𝔇.recordedNext f hk 𝔥 a).term p).label = Label.top C (n + 1) hk) (y) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).fluct y = 0 :=
  (𝔇.fluct_recordedNext f hk 𝔥 a p y).trans (Label.outerFluct_eq_zero _ hp _)

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- Iterate the recorded steps of [WL] `def:construction` with their forms and marks,
starting at any density of order zero and using the given history coefficients. -/
def recordedRun : (n : ℕ) → (h : n ≤ C.k) →
    Σ ϱ : Density C G n, (∀ i, (ϱ.term i).ComponentForm) × ϱ.TermMarks h
  | 0, _ => ⟨ϱ₀, f₀, fun _ q ↦ q.1.elim0⟩
  | n + 1, h =>
    have r := recordedRun n (Nat.le_of_succ_le h)
    ⟨𝔇.recordedNext r.2.1 h r.2.2 (a n), 𝔇.recordedNextForm r.2.1 h r.2.2 (a n),
      𝔇.recordedNextMarks r.2.1 h r.2.2 (a n)⟩

/-- On labels without large fields, initially zero records vanish throughout the
run of [WL] `def:construction`. -/
theorem fluct_recordedRun_eq_zero (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0) (n : ℕ) (h : n ≤ C.k)
    (i : (𝔇.recordedRun f₀ a n h).1.Index)
    (hi : ((𝔇.recordedRun f₀ a n h).1.term i).label = Label.top C n h) (y) :
    ((𝔇.recordedRun f₀ a n h).1.term i).fluct y = 0 := by
  cases n with
  | zero => exact h₀ i y
  | succ n => exact 𝔇.fluct_recordedNext_eq_zero _ h _ _ i hi y

end RunData

end CoreLean.WilsonLoop
