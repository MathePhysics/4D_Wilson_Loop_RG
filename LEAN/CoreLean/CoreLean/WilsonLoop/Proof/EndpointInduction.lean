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

* `IsInductiveStepSetting.exists_invariantFamily` carries an invariant on the whole family.
* `IsInductiveStepSetting.exists_dressedFamily` carries a condition on each dressed form.
* `IsInductiveStepSetting.exists_endpointFamily` constructs such families at every step,
  assuming the step for endpoint witnesses.
* `regroupingCases_congr` transfers the four cases at a fixed construction and new index.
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

/-- Transfer both witnesses of [WL] `sec:assembly` to the same new term of the same
construction, independently of the old forms. -/
theorem HasEndpointRegrouping.transfer (hr : D.HasEndpointRegrouping)
    (D' : Z.InductiveStepData Λ γs c q E n h) (hrg : D.rg = D'.rg)
    (hi : D.newIndex = D'.newIndex) : D'.HasEndpointRegrouping := by
  obtain ⟨A, hA, p, hp, A₀, h₀, hreg⟩ := hr
  change (D'.withNewIndex D'.newIndex).HasEndpointRegrouping
  rw [← hi]
  exact ⟨A, hA.transfer D' hrg, p, hp, A₀, h₀.transfer D' hrg, hreg⟩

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

/-- [WL] `cor:dressed-every-step` on one run, with a family invariant `Inv`. The constructor
`stepData` supplies the induction hypothesis at each requested index. The one-term step is
assumed here (expected from `thm:inductive-step`). It gives `Out` at the recovered
normalisation, and `collect` assembles the new witnesses into a family. -/
theorem IsInductiveStepSetting.exists_invariantFamily
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2)
    (Inv : ∀ (n : ℕ) (hn : n ≤ Z.k), RGConstruction G L →
      (∀ i, FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hZ.isLevel.le E)
        (d := fun j ↦ (E.loops.get j).2.dim)) → Prop)
    (Out : ∀ (n : ℕ) (hn : n ≤ Z.k), ℂ → ∀ i,
      FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hZ.isLevel.le E)
        (d := fun j ↦ (E.loops.get j).2.dim) → Prop)
    (base : ∃ F, Inv 0 (Nat.zero_le _) rg F)
    (stepData : ∀ (n : ℕ) (h : n + 1 ≤ Z.k) F, Inv n (Nat.le_of_succ_le h) rg F →
      ∀ i, ∃ D : Z.InductiveStepData Λ γs c q E n h,
        D.oldForm = F ∧ D.rg = rg ∧ D.newIndex = i)
    (step : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h),
      Inv n (Nat.le_of_succ_le h) D.rg D.oldForm →
        ∃ F, Out (n + 1) h D.newNormalisation D.newIndex F)
    (collect : ∀ n hn F, (∀ i, Out n hn (rg.ensembleStepFactor Z.setting.K q Z.gbar E n)
      i (F i)) → Inv n hn rg F)
    (n : ℕ) (hn : n ≤ Z.k) : ∃ F, Inv n hn rg F := by
  induction n with
  | zero => exact base
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih (Nat.le_of_succ_le hn)
    have hout (i : (Z.density (n + 1) hn).Index) :
        ∃ A, Out (n + 1) hn (rg.ensembleStepFactor Z.setting.K q Z.gbar E (n + 1)) i A := by
      obtain ⟨D, hOld, hrg, hi⟩ := stepData n hn F hF i
      have ho := step n hn D (by rw [hOld, hrg]; exact hF)
      unfold InductiveStepData.newNormalisation at ho
      rw [hrg, hi] at ho
      rw [hZ.ensembleStepFactor_succ hκ hn]
      exact ho
    exact ⟨_, collect _ _ (fun i ↦ (hout i).choose) fun i ↦ (hout i).choose_spec⟩

/-- [WL] `cor:dressed-every-step` with an extra condition `P₀` on each fully dressed form.
Assume it for the leading forms and assume its preservation in `thm:inductive-step`. -/
theorem IsInductiveStepSetting.exists_dressedFamily
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2)
    (P₀ : ∀ {n : ℕ} {t : CoreTerm Z.setting.cubeSystem G n},
      FullDressedLoopForm t (Z.setting.loopPath hZ.isLevel.le E)
        (d := fun j ↦ (E.loops.get j).2.dim) → Prop)
    (h₀ : ∀ t : CoreTerm Z.setting.cubeSystem G 0, P₀ (.leading t _))
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h), (∀ i, P₀ (D.oldForm i)) →
      ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F ∧ P₀ F)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k) :
    ∃ F, Z.setting.IsEnsembleFullyDressedAt rg Z.run Z.setting_eq c q hZ.isLevel.le E hG n hn F ∧
      Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq c q hZ.isLevel.le E hG n hn F ∧
      ∀ i, P₀ (F i) := by
  refine hZ.exists_invariantFamily (c := c) hκ
    (fun n hn rg F ↦
      Z.setting.IsEnsembleFullyDressedAt rg Z.run Z.setting_eq c q hZ.isLevel.le E hG n hn F ∧
      Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq c q hZ.isLevel.le E hG n hn F ∧
      ∀ i, P₀ (F i))
    (fun n hn κ i F ↦
      F.IsFullyDressedFormOf (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants
        (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ
        (Z.setting.carriedLoop Z.runData Z.run.β Z.run.x
          (Z.setting.ensembleObservable hZ.isLevel.le E)
          (Z.setting.measurable_ensembleObservable hZ.isLevel.le E) n hn i) ∧
      Z.setting.HasFlatRegularPart Z.runData Z.run.β Z.run.x
        (Z.setting.ensembleObservable hZ.isLevel.le E)
        (Z.setting.measurable_ensembleObservable hZ.isLevel.le E)
        (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.setting.loopPath hZ.isLevel.le E)
        c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ
        n hn i F ∧ P₀ F) ?_ ?_ ?_ ?_ n hn
  · exact ⟨_, Z.setting.isEnsembleFullyDressedAt_leading rg Z.run Z.setting_eq c q _ E hG _,
      Z.setting.hasEnsembleFlatRegularParts_leading rg Z.run Z.setting_eq c q _ E hG _,
      fun _ ↦ h₀ _⟩
  · rintro n h F ⟨hf, hflat, _⟩ i
    exact ⟨{ rg, isInductiveStepSetting := hZ, hasRunRecoveredStepFactorsAt := hκ,
             lieInput := hG, oldForm := F, isEnsembleFullyDressedAt_oldForm := hf,
             hasEnsembleFlatRegularParts_oldForm := hflat, newIndex := i }, rfl, rfl, rfl⟩
  · intro n h D hin
    obtain ⟨F, hf, hflat, hp⟩ := hs n h D hin.2.2
    exact ⟨F, hf, hflat.hasFlatRegularPart, hp⟩
  · exact fun _ _ _ hout ↦
      ⟨fun i ↦ (hout i).1, fun i ↦ (hout i).2.1, fun i ↦ (hout i).2.2⟩

omit [NeZero L] in
/-- The leading forms are their own flat witnesses at the endpoint of [WL]
`def:dressed-loop`(i), since they have no groups. -/
theorem IsInductiveStepSetting.isEndpointFamily_zero
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (c : DressedRunConstants Λ PC.A₁ PC.p₀) (hG : G.LieInput) :
    Z.IsEndpointFamily c hZ.isLevel.le E hG 0 (Nat.zero_le _) rg (fun _ ↦ .leading _ _) := by
  intro i
  have hlead := Z.setting.isEnsembleFullyDressedAt_leading rg Z.run Z.setting_eq c q
    hZ.isLevel.le E hG (Nat.zero_le _) i
  have hθ := FullDressedLoopForm.IsEndpointFormOf.mk hlead
    (fun _ hW ↦ (Set.notMem_empty _ hW).elim)
  exact ⟨hθ, i, Label.noLargeFields_iff_Z_eq_empty.2 (Label.Z_zero _), _, hθ, .refl _⟩

/-- [WL] `cor:dressed-every-step` with the endpoint choice, assuming the one-term step of
`sec:assembly` for endpoint inputs. The old forms supplied to that step come from the preceding
stage of this induction. -/
theorem IsInductiveStepSetting.exists_endpointFamily
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2)
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h),
      D.HasEndpointInputs → D.HasEndpointOutput)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k) :
    ∃ F, Z.IsEndpointFamily c hZ.isLevel.le E hG n hn rg F :=
  hZ.exists_invariantFamily (c := c) hκ (Z.IsEndpointFamily c hZ.isLevel.le E hG)
    (fun n hn κ i F ↦ Z.IsEndpointForm c hZ.isLevel.le E hG κ n hn i F ∧
      Z.HasEndpointFlatRegularPart c hZ.isLevel.le E hG κ n hn i F)
    ⟨_, hZ.isEndpointFamily_zero c hG⟩
    (fun _ _ _ hF i ↦ ⟨hF.stepData hZ hκ i, rfl, rfl, rfl⟩)
    hs (fun _ _ _ hF ↦ hF) n hn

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
  exact (hs n h D' hin).transfer D hrg hi

end ChainRunSetting

namespace TubeSetting

/-- The four cases of [WL] `sec:assembly` are independent of the representation chosen for
the old loops. The new index fixes the carried loop, the construction fixes the normalisation,
and the Lie input is a proposition. -/
theorem regroupingCases_congr {C : PreCouplingConstants L} {γ : ℝ} {hγ : C.IsSmallCoupling γ}
    {Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    {n : ℕ} {h : n + 1 ≤ Z.k} {γs : StoppingCouplingBound} {c : DressedRunConstants Λ C.A₁ C.p₀}
    {D D' : Z.InductiveStepData Λ γs c q E n h} (hr : D.rg = D'.rg)
    (hi : D.newIndex = D'.newIndex) :
    RegroupingCases C P eMc O Hc Λ D ↔ RegroupingCases C P eMc O Hc Λ D' := by
  suffices transfer : ∀ A B : Z.InductiveStepData Λ γs c q E n h, A.rg = B.rg →
      A.newIndex = B.newIndex → RegroupingCases C P eMc O Hc Λ A →
        RegroupingCases C P eMc O Hc Λ B from
    ⟨transfer D D' hr hi, transfer D' D hr.symm hi.symm⟩
  rintro A B hrg hidx ⟨h₁, h₂, h₃, h₄⟩
  change RegroupingCases C P eMc O Hc Λ (B.withNewIndex B.newIndex)
  rw [← hidx]
  refine ⟨fun hR hp ↦ (h₁ hR hp).imp ?flat, fun hR hp ↦ (h₂ hR hp).imp ?flatR,
    fun hR hp ↦ (h₃ hR hp).imp ?large, fun hR hp ↦ (h₄ hR hp).imp ?largeR⟩
  case flat | flatR =>
    rintro F ⟨hF, hl⟩
    exact ⟨hF.transfer B hrg, hl⟩
  case large | largeR =>
    rintro p ⟨hp, F₀, h₀, hl₀, F, hF, hl, hreg⟩
    exact ⟨hp, F₀, h₀.transfer B hrg, hl₀, F, hF.transfer B hrg, hl, hreg⟩

/-- The endpoint construction suffices for all four cases of [WL] `sec:assembly` on general
input data. The family, stopping bound, coupling range and requirements on the run are unchanged. -/
theorem InductiveStepAt.regroupingCases_of_endpoint {C : PreCouplingConstants L}
    {J : DensityConstructionConstants → Prop} {I : FixedNumbers G L → Prop}
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀}
    (hs : InductiveStepAt C P eMc O Hc Λ J I c fun D ↦
      D.HasEndpointInputs → D.HasEndpointRegrouping) :
    InductiveStepAt C P eMc O Hc Λ J I c (RegroupingCases C P eMc O Hc Λ) := by
  obtain ⟨γs, hs⟩ := hs
  refine ⟨γs, ?_⟩
  filter_upwards [hs] with γ hs hγ Z hd q E n h D₀
  specialize hs hγ Z hd q E
  obtain ⟨D, hin, hrg, hi⟩ := D₀.exists_endpointStepData fun j hj A hA ↦
    (hs j hj A hA).hasEndpointOutput
  apply (regroupingCases_congr (D := D) (D' := D₀) hrg hi).mp
  obtain ⟨A, hA, p, hp, A₀, h₀, hr⟩ := hs n h D hin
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
