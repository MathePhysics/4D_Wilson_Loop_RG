module

public import CoreLean.WilsonLoop.Proof.InductiveStepAssembly

/-!
# The endpoint choice in the construction of dressed loops — [WL] `sec:assembly`

## Main definitions

* `IsEndpointForm` represents the carried loop with `θ(W) = ν σ(W)/16` on every group.
* `HasEndpointFlatRegularPart` places the regular groups in such a form on a flat term.
* `IsEndpointFamily` requires both properties at every term of a step.
* `IsEndpointFamily.stepData` builds the step data at a given new index from such a family.
* `InductiveStepData.HasEndpointInputs` requires an endpoint family at the old step.
* `InductiveStepData.HasEndpointOutput` asks for a form and a flat witness at the new term.
* `InductiveStepData.IsEndpointRegroupedForm` combines regrouping, scalar recovery and the
  endpoint choice on one form.
* `InductiveStepData.HasEndpointRegrouping` asks for this choice before scalar recovery, both
  on the new term and on a flat term containing its regular groups.

## Main statements

* `IsInductiveStepSetting.exists_endpointFamily` constructs such families at every step,
  assuming the step for endpoint witnesses.
* `InductiveStepAt.regroupingCases_of_endpoint` recovers the general regrouping claim at the
  same constants.

## Implementation notes

The value carried to a new term depends on the run, the ensemble and the new index. Its
normalisation uses the construction and the recovered factors. Neither reads the supplied old
forms. We can therefore construct witnesses internally without changing the exponents of a
given form, which could invalidate its production bounds.

## References

[WL] `def:dressed-loop`(i), `sec:assembly`, `thm:inductive-step`, `cor:dressed-every-step`,
`prop:old-regions`(ii), `eq:recover-step`.
-/

@[expose] public section

open scoped NNReal

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {γs : StoppingCouplingBound}

namespace ChainRunSetting

section Family

variable (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ) (n : ℕ) (hn : n ≤ Z.k)

/-- The carried loop on term `i` has the supplied form at the endpoint of [WL]
`def:dressed-loop`(i), with normalisation `κ₀`. -/
abbrev IsEndpointForm (i : (Z.density n hn).Index)
    (F : FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)) : Prop :=
  F.IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants
    (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀
    (Z.setting.carriedLoop Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn i)

/-- [WL] `prop:old-regions`(ii) with an endpoint witness on a flat term. Only the witness
is required to be fully dressed. -/
def HasEndpointFlatRegularPart (i : (Z.density n hn).Index)
    (F : FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)) : Prop :=
  ∃ p, ((Z.density n hn).term p).label.NoLargeFields ∧
    ∃ F₀, Z.IsEndpointForm c hq E hG κ₀ n hn p F₀ ∧ F.RegularPartIn F₀

/-- The forms and their flat witnesses use the choice of [WL] `sec:assembly` at step `n`. -/
def IsEndpointFamily (rg : RGConstruction G L)
    (F : ∀ i, FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)) : Prop :=
  ∀ i, Z.IsEndpointForm c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn i (F i) ∧
    Z.HasEndpointFlatRegularPart c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E n)
      n hn i (F i)

end Family

variable {Z : PC.ChainRunSetting G P eMc O Hc} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
  {q : ℕ} {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
  {n : ℕ} {h : n + 1 ≤ Z.k} {rg : RGConstruction G L}

namespace InductiveStepData

variable (D : Z.InductiveStepData Λ γs c q E n h)

/-- The extra invariant of [WL] `sec:assembly` on the old forms and flat witnesses. -/
def HasEndpointInputs : Prop :=
  Z.IsEndpointFamily c D.isLevel.le E D.lieInput n (Nat.le_of_succ_le h) D.rg D.oldForm

/-- The conclusion at one term of [WL] `thm:inductive-step` with the endpoint choice on
both the new form and its flat witness. -/
def HasEndpointOutput : Prop :=
  ∃ F, Z.IsEndpointForm c D.isLevel.le E D.lieInput D.newNormalisation (n + 1) h D.newIndex F ∧
    Z.HasEndpointFlatRegularPart c D.isLevel.le E D.lieInput D.newNormalisation (n + 1) h
      D.newIndex F

/-- The two parts of [WL] `sec:assembly` with a common choice of interaction exponent.
Changing the scalars preserves the groups and their exponents. -/
structure IsEndpointRegroupedForm (F : D.NewForm) : Prop extends D.IsRegroupedForm F where
  /-- Scalar recovery with the bounds of the run. -/
  hasFlatPart : D.HasFlatPart F
  /-- The endpoint of the interval in [WL] `def:dressed-loop`(i). -/
  hasProductionTheta : F.toDressedLoopForm.HasProductionTheta c.ν

/-- [WL] `sec:assembly`, `prop:old-regions`(ii), simultaneously for ordinary and operation
steps. On a flat term one can use the same form twice by `RegularPartIn.refl`. -/
def HasEndpointRegrouping : Prop :=
  ∃ F, D.IsEndpointRegroupedForm F ∧ ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
    ∃ F₀, (D.withNewIndex p).IsEndpointRegroupedForm F₀ ∧ F.RegularPartIn F₀

variable {D}

/-- A regrouped form in [WL] `sec:assembly` transfers to other data for the same construction
at the same new index. The Lie input is a proof, so its choice is immaterial. -/
theorem IsRegroupedForm.transfer {F : D.NewForm} (hF : D.IsRegroupedForm F)
    (D' : Z.InductiveStepData Λ γs c q E n h) (hrg : D.rg = D'.rg) :
    (D'.withNewIndex D.newIndex).IsRegroupedForm F where
  localTerm_last := hF.localTerm_last
  isFullyDressed := hF.isFullyDressed
  value_eq := by
    have hv := hF.value_eq
    unfold oldNormalisation at hv
    rw [hrg] at hv
    exact hv

/-- The transfer of a regrouped form also preserves the flat part and the choice of
exponent in [WL] `sec:assembly`. -/
theorem IsEndpointRegroupedForm.transfer {F : D.NewForm} (hF : D.IsEndpointRegroupedForm F)
    (D' : Z.InductiveStepData Λ γs c q E n h) (hrg : D.rg = D'.rg) :
    (D'.withNewIndex D.newIndex).IsEndpointRegroupedForm F :=
  ⟨hF.toIsRegroupedForm.transfer D' hrg, hF.hasFlatPart, hF.hasProductionTheta⟩

/-- Scalar recovery in [WL] `eq:recover-step` retains the chosen exponent. -/
theorem IsEndpointRegroupedForm.exists_endpointForm {F : D.NewForm}
    (hF : D.IsEndpointRegroupedForm F) :
    ∃ a e, Z.IsEndpointForm c D.isLevel.le E D.lieInput D.newNormalisation (n + 1) h
      D.newIndex (F.withScalars a e) := by
  obtain ⟨a, e, hv⟩ := D.exists_newForm_of_isRegroupedForm hF.toIsRegroupedForm hF.hasFlatPart
  exact ⟨a, e, hv, hF.hasProductionTheta⟩

/-- Complete both forms in [WL] `sec:assembly`, preserving the inclusion of regular groups. -/
theorem HasEndpointRegrouping.hasEndpointOutput (hr : D.HasEndpointRegrouping) :
    D.HasEndpointOutput := by
  obtain ⟨F, hF, p, hp, F₀, h₀, hr⟩ := hr
  obtain ⟨a, e, hv⟩ := hF.exists_endpointForm
  obtain ⟨a₀, e₀, hv₀⟩ := h₀.exists_endpointForm
  exact ⟨_, hv, p, hp, _, hv₀, hr.withScalars a e a₀ e₀⟩

end InductiveStepData

/-- Use the constructed family as the input to [WL] `thm:inductive-step`. Forgetting the
endpoint on the terms and on the flat witnesses gives both general premises. -/
def IsEndpointFamily.stepData (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2)
    {hG : G.LieInput} {F} (hF : Z.IsEndpointFamily c hZ.isLevel.le E hG n
      (Nat.le_of_succ_le h) rg F) (i : (Z.density (n + 1) h).Index) :
    Z.InductiveStepData Λ γs c q E n h where
  rg := rg
  isInductiveStepSetting := hZ
  hasRunRecoveredStepFactorsAt := hκ
  lieInput := hG
  oldForm := F
  isEnsembleFullyDressedAt_oldForm i := (hF i).1.toIsFullyDressedFormOf
  hasEnsembleFlatRegularParts_oldForm i := by
    obtain ⟨p, hp, F₀, h₀, hr⟩ := (hF i).2
    exact ⟨p, F₀, hp, h₀.toIsFullyDressedFormOf, hr⟩
  newIndex := i

/-- [WL] `cor:dressed-every-step` with the endpoint choice, assuming the one-term step of
`sec:assembly` for endpoint inputs. The old forms supplied to that step come from the preceding
stage of this induction. -/
theorem IsInductiveStepSetting.exists_endpointFamily
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2)
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h),
      D.HasEndpointInputs → D.HasEndpointOutput)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k) :
    ∃ F, Z.IsEndpointFamily c hZ.isLevel.le E hG n hn rg F := by
  induction n with
  | zero =>
    have hlead := Z.setting.isEnsembleFullyDressedAt_leading rg Z.run Z.setting_eq c q
      hZ.isLevel.le E hG hn
    refine ⟨fun _ ↦ .leading _ _, fun i ↦ ?_⟩
    have hθ := FullDressedLoopForm.IsEndpointFormOf.mk (hlead i)
      (fun _ hW ↦ (Set.notMem_empty _ hW).elim)
    exact ⟨hθ, i, Label.noLargeFields_iff_Z_eq_empty.2 (Label.Z_zero _), _, hθ, .refl _⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih (Nat.le_of_succ_le hn)
    have hout i := hs n hn (hF.stepData hZ hκ i) hF
    refine ⟨fun i ↦ (hout i).choose, fun i ↦ ?_⟩
    rw [hZ.ensembleStepFactor_succ hκ hn]
    exact (hout i).choose_spec

/-- Assuming the endpoint step, the induction of [WL] `cor:dressed-every-step` supplies
endpoint inputs for the same construction and new term. -/
theorem InductiveStepData.exists_endpointStepData (D : Z.InductiveStepData Λ γs c q E n h)
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h),
      D.HasEndpointInputs → D.HasEndpointOutput) :
    ∃ D' : Z.InductiveStepData Λ γs c q E n h,
      D'.HasEndpointInputs ∧ D'.rg = D.rg ∧ D'.newIndex = D.newIndex := by
  obtain ⟨F, hF⟩ := D.isInductiveStepSetting.exists_endpointFamily
    D.hasRunRecoveredStepFactorsAt hs D.lieInput n (Nat.le_of_succ_le h)
  exact ⟨hF.stepData D.isInductiveStepSetting D.hasRunRecoveredStepFactorsAt D.newIndex,
    hF, rfl, rfl⟩

/-- [WL] `thm:inductive-step` for general input data follows from the endpoint step on the
same run. No relation between the supplied and constructed old forms is needed. -/
theorem InductiveStepData.exists_newForm_of_endpoint (D : Z.InductiveStepData Λ γs c q E n h)
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h),
      D.HasEndpointInputs → D.HasEndpointOutput) :
    ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F := by
  obtain ⟨D', hin, hrg, hi⟩ := D.exists_endpointStepData hs
  have hout := hs n h D' hin
  unfold InductiveStepData.HasEndpointOutput InductiveStepData.newNormalisation at hout
  rw [hrg, hi] at hout
  obtain ⟨A, hA, p, hp, A₀, h₀, hr⟩ := hout
  exact ⟨A, hA.toIsFullyDressedFormOf, p, hp, A₀, h₀.toIsFullyDressedFormOf, hr⟩

/-- The regrouped witnesses of [WL] `sec:assembly` can be constructed at the same new index
even if the supplied old forms use different exponents. -/
theorem InductiveStepData.hasEndpointRegrouping_of_step (D : Z.InductiveStepData Λ γs c q E n h)
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h),
      D.HasEndpointInputs → D.HasEndpointRegrouping) : D.HasEndpointRegrouping := by
  obtain ⟨D', hin, hrg, hi⟩ := D.exists_endpointStepData
    fun j hj A hA ↦ (hs j hj A hA).hasEndpointOutput
  obtain ⟨A, hA, p, hp, A₀, h₀, hr⟩ := hs n h D' hin
  change (D.withNewIndex D.newIndex).HasEndpointRegrouping
  rw [← hi]
  exact ⟨A, hA.transfer D hrg, p, hp, A₀, h₀.transfer D hrg, hr⟩

end ChainRunSetting

namespace TubeSetting

/-- The endpoint construction suffices for all four cases of [WL] `sec:assembly` on general
input data. The family, stopping bound, coupling range and requirements on the run are unchanged. -/
theorem InductiveStepAt.regroupingCases_of_endpoint {C : PreCouplingConstants L}
    {J : DensityConstructionConstants → Prop} {I : FixedNumbers → Prop}
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀}
    (hs : InductiveStepAt C P eMc O Hc Λ J I c fun D ↦
      D.HasEndpointInputs → D.HasEndpointRegrouping) :
    InductiveStepAt C P eMc O Hc Λ J I c (RegroupingCases C P eMc O Hc Λ) := by
  obtain ⟨γs, hs⟩ := hs
  refine ⟨γs, ?_⟩
  filter_upwards [hs] with γ hs hγ Z hd hI q E n h D
  obtain ⟨A, hA, p, hp, A₀, h₀, hr⟩ := D.hasEndpointRegrouping_of_step (hs hγ Z hd hI q E)
  have hflat : ∃ F, D.IsRegroupedForm F ∧ D.HasFlatPart F :=
    ⟨A, hA.toIsRegroupedForm, hA.hasFlatPart⟩
  have hatt : ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
      ∃ F₀, (D.withNewIndex p).IsRegroupedForm F₀ ∧ (D.withNewIndex p).HasFlatPart F₀ ∧
        ∃ F, D.IsRegroupedForm F ∧ D.HasFlatPart F ∧ F.RegularPartIn F₀ :=
    ⟨p, hp, A₀, h₀.toIsRegroupedForm, h₀.hasFlatPart,
      A, hA.toIsRegroupedForm, hA.hasFlatPart, hr⟩
  exact ⟨fun _ _ ↦ hflat, fun _ _ ↦ hflat, fun _ _ ↦ hatt, fun _ _ ↦ hatt⟩

end TubeSetting

end CoreLean.WilsonLoop.ParameterConstants
