module

public import CoreLean.WilsonLoop.Proof.InductiveStepAssembly

/-!
# Replacing the old form of a flat term — [WL] `prop:old-regions`(ii)

The flat clause of the step `n` gives each old form a witness on a term without large-field
regions, which need not be the old form of that term.  The data of the inductive step with the old
form of that term replaced by the witness are again data of the inductive step, at the same new
term, with the same loop and the same normalisation.  This is how [WL] `prop:old-regions`(ii)
compares the groups of a term with those of a term without large-field regions.

## Main definitions

* `InductiveStepData.OldForm`, `InductiveStepData.IsOldForm`: the forms of a term of the step `n`,
  and those which are fully dressed forms of the loop carried to it.
* `InductiveStepData.updateOldForm`: the data with the old form of a flat term replaced.

## References

* [WL] `thm:inductive-step`, `prop:old-regions`(ii), `sec:assembly`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting.InductiveStepData

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}
  {Λstar : ℝ} {γs : StoppingCouplingBound} {c : DressedRunConstants Λstar PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
  (D : Z.InductiveStepData Λstar γs c q E n h)

/-! ### The old terms and their forms -/

/-- The indices of the terms of `ϱ^h_n`, the density before the step. -/
abbrev OldIndex (_D : Z.InductiveStepData Λstar γs c q E n h) : Type _ :=
  (Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
    (Nat.le_of_succ_le h)).Index

/-- The term `i` of `ϱ^h_n`. -/
abbrev oldTerm (i : D.OldIndex) : CoreTerm Z.setting.cubeSystem G n :=
  (Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
    (Nat.le_of_succ_le h)).term i

/-- The forms of the dressed loops of the ensemble on the term `i` of `ϱ^h_n`, the type of
`InductiveStepData.oldForm` at `i`. -/
abbrev OldForm (i : D.OldIndex) : Type _ :=
  FullDressedLoopForm (D.oldTerm i) (Z.setting.loopPath D.isLevel.le E)
    (d := fun c ↦ E.loops[c].2.dim)

/-- The loop carried to the term `i` of `ϱ^h_n` ([WL] `eq:carried-step`). -/
abbrev oldLoop (i : D.OldIndex) : (D.oldTerm i).Field → ℂ :=
  Z.setting.carriedLoop (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
    (Z.setting.ensembleObservable D.isLevel.le E)
    (Z.setting.measurable_ensembleObservable D.isLevel.le E) n (Nat.le_of_succ_le h) i

/-- **A form of an old term in the strong class** ([WL] `thm:inductive-step`, the induction
hypothesis at one term): `F` is fully dressed with the bounds of the run, and its value with the
normalisation `κ^{(n)}` is the loop carried to the term `i`.  It is the clause
`InductiveStepData.isEnsembleFullyDressedAt_oldForm` at `i`, for any form. -/
abbrev IsOldForm (i : D.OldIndex) (F : D.OldForm i) : Prop :=
  F.IsFullyDressedFormOf (fun c ↦ E.loops[c].2.toUnitaryRep) c.toDressedLoopConstants
    (Z.setting.runBounds c Z.run.x E) (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) D.lieInput
    D.oldNormalisation (D.oldLoop i)

/-! ### The data with an old form replaced -/

variable (i₀ : D.OldIndex) (F₀ : D.OldForm i₀) (hi₀ : (D.oldTerm i₀).label.NoLargeFields)
  (hF₀ : D.IsOldForm i₀ F₀)

open Classical in
/-- **The data of the step with the old form of a flat term replaced** ([WL]
`prop:old-regions`(ii)): the old form of the term `i₀` of `ϱ^h_n`, which has no large-field
regions, becomes `F₀`, a fully dressed form of the loop carried to `i₀`.  The form `F₀` is its own
flat witness, and the other old forms keep their witnesses, which do not depend on the family of
old forms. -/
def updateOldForm : Z.InductiveStepData Λstar γs c q E n h :=
  { D with
    oldForm := Function.update D.oldForm i₀ F₀
    isEnsembleFullyDressedAt_oldForm := fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [Function.update_self]
        exact hF₀
      · rw [Function.update_of_ne hi]
        exact D.isEnsembleFullyDressedAt_oldForm i
    hasEnsembleFlatRegularParts_oldForm := fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [Function.update_self]
        exact .of_noLargeFields hi₀ hF₀
      · rw [Function.update_of_ne hi]
        exact D.hasEnsembleFlatRegularParts_oldForm i }

open Classical in
theorem oldForm_updateOldForm :
    (D.updateOldForm i₀ F₀ hi₀ hF₀).oldForm = Function.update D.oldForm i₀ F₀ :=
  rfl

/-- The old form of the term `i₀` is the new one. -/
@[simp]
theorem oldForm_updateOldForm_self : (D.updateOldForm i₀ F₀ hi₀ hF₀).oldForm i₀ = F₀ := by
  classical
  rw [oldForm_updateOldForm, Function.update_self]

variable {i₀} in
/-- The old forms of the other terms are unchanged. -/
@[simp]
theorem oldForm_updateOldForm_of_ne {i : D.OldIndex} (hi : i ≠ i₀) :
    (D.updateOldForm i₀ F₀ hi₀ hF₀).oldForm i = D.oldForm i := by
  classical
  rw [oldForm_updateOldForm, Function.update_of_ne hi]

@[simp]
theorem newTerm_updateOldForm : (D.updateOldForm i₀ F₀ hi₀ hF₀).newTerm = D.newTerm :=
  rfl

@[simp]
theorem newLoop_updateOldForm : (D.updateOldForm i₀ F₀ hi₀ hF₀).newLoop = D.newLoop :=
  rfl

@[simp]
theorem newNormalisation_updateOldForm :
    (D.updateOldForm i₀ F₀ hi₀ hF₀).newNormalisation = D.newNormalisation :=
  rfl

@[simp]
theorem recoveredStepFactor_updateOldForm :
    (D.updateOldForm i₀ F₀ hi₀ hF₀).recoveredStepFactor = D.recoveredStepFactor :=
  rfl

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting.InductiveStepData
