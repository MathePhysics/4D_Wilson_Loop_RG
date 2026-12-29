module

public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.ConstructionROperation
public import CoreLean.WilsonLoop.Core.HistoryFactorGauge
public import CoreLean.WilsonLoop.Core.OperationIntegrandGauge
public import CoreLean.WilsonLoop.Core.RIntegratedMean
public import CoreLean.WilsonLoop.Core.StepRunInvariance

/-!
# The step and the operation `𝐑` keep the gauge invariance of the terms — `thm:r-operation`

The property `GaugeAction.IsRunInvariant` (`Core/GaugeActionAE.lean`) is what an induction along the
run carries for the proof of Core `lem:step-term` (`Continuum Limit Drafts/BALABAN_CORE.tex`,
"The identity of the step"): the state of a term transforms with its fields under the gauge
transformations of its label, and its integrand, and the integrand times a further factor, are
invariant at almost every field.  This file proves that the operation `𝐑` of the construction, which
integrates the old fields of the first class out, keeps it, and that the step `F T` with the factor
of the history does, from the statement that the step `T` keeps it
(`Density.exists_isRunInvariant_stepComponentForm`, `sorry`).

## Main statements

* `Density.exists_isRunInvariant_stepOptComponentForm`: the terms of `F T ϱ` have the property, with
  the factor which the step carries, if those of `ϱ` have it.
* `Density.exists_isRunInvariant_rCoreMeanFormOn`: the terms of `𝐑ϱ` have the property, with the
  factor which the operation carries, if those of `ϱ` have it.

## Implementation notes

* **Almost every field.**  The new integrand of an operation is an integral over old fields in
  coordinates which are chosen, and known up to null sets only.  At every field the invariance is
  false in general.
* **The outer variables.**  The operation asks that they vanish near the first class
  (`GaugeAction.StateCovariant.rCoreForm`).  Along the run as it is formed now they vanish
  everywhere (debt #920; `RunData.outerVariables_run_eq_zero`).
* **Not in the Core.**  The group of a label is not in the Core (`Core/LabelGaugeGroup.lean`).

## References

* Core, `lem:step-term`, `thm:step-density`, `def:r-operation`, `thm:r-operation`,
  `def:density`(iv), `thm:inductive`.
* [WL], `prop:step-identity`, `eq:carried-step`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

namespace Density

open DensityTerm.ComponentForm

variable [NeZero N] {ϱ : Density C G n} {c : DensityConstants C G}
  {F : ∀ i, (ϱ.term i).ComponentForm} {W : ∀ i, (ϱ.term i).Field → ℂ}

/-- **The step with the factor of the history keeps the gauge invariance of the terms** (Core,
`lem:step-term`, `thm:step-density`; [WL] `prop:step-identity`, `eq:history-factor`): if the terms
of `ϱ` have actions with which they are invariant, together with the factors `W`, the terms of
`F T ϱ` have such actions, together with the factors which the step carries.  The labels are
separated, the step data carry the forms `F` of the terms and bounded factors
(`StepData.FactorHyp`), and the setting is that of `thm:minimiser`.  The step `T` keeps the property
(`exists_isRunInvariant_stepComponentForm`, `sorry`), and the factor of the history is invariant
(`CoreTerm.isInvariant_historyFactor`). -/
theorem exists_isRunInvariant_stepOptComponentForm {hk : n < C.k}
    (hF : ∀ i, ∃ a : (F i).GaugeAction, a.IsRunInvariant (W i)) (hW : ∀ i, Measurable (W i))
    (hl : ∀ i, (F i).StateLocal) (hℓ : ∀ i, (ϱ.term i).label.Separated)
    (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc) (s : ℝ)
    {σ : Option (ϱ.StepData c hk)} (hσ : ∀ τ ∈ σ, τ.FactorHyp)
    (hσF : ∀ τ ∈ σ, ∀ i, τ.componentForm i = F i) (p : ((ϱ.stepOpt σ).mulFactor s).Index) :
    ∃ a : (stepOptComponentForm s σ p).GaugeAction, a.IsRunInvariant (stepOptFactor W σ p) := by
  refine forall_stepOpt (p := fun σ p ↦ ∃ a : (stepOptComponentForm s σ p).GaugeAction,
    a.IsRunInvariant (stepOptFactor W σ p)) (fun σ h p ↦ ?_) p
  obtain ⟨_, ha⟩ := hσF σ h p.1 ▸ hF p.1
  obtain ⟨-, ⟨_, hB, hN⟩, hΩ, hϑ⟩ := hσ σ h p.1
  obtain ⟨_, h⟩ := exists_isRunInvariant_stepComponentForm σ p hB hN hϑ (hΩ _) (hℓ p.1)
    (hσF σ h p.1 ▸ hl p.1) (hW p.1) ha
  exact ⟨_, h.mulIntegrand (CoreTerm.measurable_historyFactor _ s)
    (CoreTerm.isInvariant_historyFactor h.stateCovariant
      ((ϱ.term p.1).hasAxialBackground_newStepTerm c _ _ _ _ _ _ _) n.succ_pos
      (Label.step_separated _ (σ.setting p.1).hLR (hℓ p.1)) hS
      ((ϱ.term p.1).isCutoff_newStepTerm c _ _ _ _ _ _ _).eq_zero s).isAEInvariant⟩

/-- **The operation `𝐑` keeps the gauge invariance of a term** (for the operation of Core
`def:r-operation`, `thm:r-operation`; [WL] `eq:carried-step`): if a positive term of a fresh density
`ϱ` has an action with which it is invariant, together with the factor `W`, every term of `𝐑ϱ` which
the operation makes of it has such an action, together with the factor which the operation carries,
for the integrals of the construction, a spaced label, a local state, no outer variables near the
first class (`h₀`, see `GaugeAction.StateCovariant.rCoreForm`) and an integrable product of the
integrand with `W`.  All the hypotheses are about the one term. -/
theorem exists_isRunInvariant_rCoreMeanFormOn {P : ROperationParams} {J : Set ϱ.Index}
    {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {s : ℝ} {𝔱 : TransportRule G C.toScales} {R : ℝ} {L : ℕ}
    {K : MinimiserConstants G R L} {hr : G.IsLogRadius R} {hG : G.LieInput} {eMc : ℕ}
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    {a : (F p.1).GaugeAction} (ha : a.IsRunInvariant (W p.1)) (hW : Measurable (W p.1))
    (hl : (F p.1).StateLocal) (hℓ : (ϱ.term p.1).label.IsSpaced)
    (h₀ : ∀ (y : (F p.1).RSpace P hL p.2.2.choice) j (hj : j ≤ C.k) μ z,
      (C.cells j hj).centre z ∈ p.2.2.choice.firstNbhd →
        (ϱ.term p.1).outerVariables ((D p.1).basePoint y) j μ z = 0)
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (hD : (D p.1).IsConstruction (S p.1) hL 𝔫 s)
    (hT : (ϱ.term p.1).IsIntegratedOutSetting P (S p.1) 𝔫 p.2.1.extend s c)
    (hpos : (ϱ.term p.1).IsPositive)
    (hint : Integrable (fun x ↦ (ϱ.term p.1).integrand x * W p.1 x) (ϱ.term p.1).measure) :
    ∃ b : (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).GaugeAction,
      b.IsRunInvariant (rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 W p) := by
  have hρ := p.2.2.treatsSmallOld
  have hρS := p.2.2.treated_subset
  have h : (a.rCoreForm (D p.1) hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).IsRunInvariant
      ((D p.1).rCarried hL 𝔫 p.2.1.extend s (ρ := p.2.2.choice) (W p.1)) :=
    { stateCovariant := ha.stateCovariant.rCoreForm hl hρ h₀
      integrand := ha.integrand.integrand_rCoreTerm hS ha.stateCovariant hℓ.separated
        hℓ.isolatedRelics hρ hD hρS hT
      integrand_mul := GaugeAction.IsAEInvariant.integrand_mul_rCarried hS ha.stateCovariant
        hℓ.separated hℓ.isolatedRelics hρ hD hρS hT hpos hW ha.integrand_mul hint }
  exact ⟨_, h.mulIntegrand measurable_const fun _ ↦ .of_forall fun _ ↦ rfl⟩

end Density

end WilsonLoop

end CoreLean
