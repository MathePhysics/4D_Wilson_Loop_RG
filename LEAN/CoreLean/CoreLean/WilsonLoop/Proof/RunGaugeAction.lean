module

public import CoreLean.WilsonLoop.Core.DensityGaugeAction
public import CoreLean.WilsonLoop.Core.DensityIntegrable
public import CoreLean.WilsonLoop.Proof.OperationData
public import CoreLean.WilsonLoop.Proof.RunLabels
public import CoreLean.WilsonLoop.Proof.RunOuterVariables

/-!
# The terms of the run are invariant under the gauge transformations of their labels

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `prop:step-identity`) and the
proof of Core `lem:step-term` (`Continuum Limit Drafts/BALABAN_CORE.tex`, "The identity of the
step") use the gauge invariance of the integrand of every term of the construction, and of its
product with the carried loop.  This file proves it along a run, by induction on the order: the term
of `ϱ₀` and the loop are gauge invariant, and the step with the factor of the history and the
operation `𝐑` keep the property (`Core/DensityGaugeAction.lean`).  For the step this rests on the
statement `Density.exists_isRunInvariant_stepComponentForm` (`sorry`).

## Main statements

* `RunData.exists_isRunInvariant_nextForm`: one step `𝐑 F T` keeps the property.
* `RunData.exists_isRunInvariant_run`: **along a run**, at every order, every term has an action of
  the group of its label on its fields with which its state transforms, and for which its integrand,
  and the integrand times the carried factor, are invariant, for each transformation at almost every
  field.
* `RunData.norm_carriedFactor_le`: the carried factor keeps its bound.

The case of the run of a history is
`ParameterConstants.TubeSetting.exists_isRunInvariant_historyForm` (`Proof/NumeratorIntegral.lean`).

## References

* Core, `lem:step-term`, `thm:inductive`, `thm:r-operation`, `def:density`(iv).
* [WL], `prop:step-identity`, `eq:carried-step`, `eq:history-factor`, `thm:densities`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

open DensityTerm.ComponentForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable (𝔇 : RunData C G)

variable {𝔇} in
/-- **`𝐑 F T` keeps the gauge invariance of the terms** (Core, `lem:step-term`, `thm:r-operation`;
[WL] `prop:step-identity`, `eq:carried-step`), with the factors which one step carries, for a
positive density with spaced labels, local states, no outer variables and bounded factors `W`, whose
step data carry bounded factors (`Density.StepData.FactorHyp`), such that the terms of `F T ϱ` are
terms of a fresh density (`Density.IsIntegratedOutSetting`). -/
theorem exists_isRunInvariant_nextForm {n : ℕ} {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    {W : ∀ i, (ϱ.term i).Field → ℂ}
    (hf : ∀ i, ∃ b : (f i).GaugeAction, b.IsRunInvariant (W i)) (hW : ∀ i, Measurable (W i))
    {B : ℝ} (hB : ∀ i x, ‖W i x‖ ≤ B) (hl : ∀ i, (f i).StateLocal)
    (h₀ : ∀ i x, (ϱ.term i).outerVariables x = 0)
    (hℓ : ∀ i, (ϱ.term i).label.IsSpaced) (hpos : ϱ.toDensityExpansion.IsPositive)
    (hσ : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp)
    (hS : 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc) {a : ℝ}
    (hT : (𝔇.fresh f hk a).IsIntegratedOutSetting (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a)
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c) (p : (𝔇.next f hk 𝔥 a).Index) :
    ∃ b : (𝔇.nextForm f hk 𝔥 a p).GaugeAction, b.IsRunInvariant (𝔇.nextFactor f W hk 𝔥 a p) := by
  obtain ⟨_, hb⟩ := Density.exists_isRunInvariant_stepOptComponentForm hf hW hl
    (fun i ↦ (hℓ i).separated) hS a hσ
    (fun _ hτ ↦ 𝔇.componentForm_eq_of_mem_stepData hτ) p.1.1
  have hTp := hT p.1.1 p.2.1
  exact Density.exists_isRunInvariant_rCoreMeanFormOn p hb
    (Density.measurable_stepOptFactor W _ p.1.1)
    (Density.stateLocal_stepOptComponentForm a (𝔇.stepData f hk)
      (fun _ hτ i ↦ 𝔇.componentForm_eq_of_mem_stepData hτ i ▸ hl i) p.1.1)
    (Density.isSpaced_label_stepOpt hℓ _ p.1.1)
    (fun y j _ μ z _ ↦ by rw [𝔇.outerVariables_fresh_eq_zero (f := f) h₀ a p.1.1]; rfl) hS
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _ p.1) hTp
    (𝔇.isPositive_fresh hpos hk a p.1.1)
    (hTp.integrable.mul_bdd
      (Density.measurable_stepOptFactor W _ p.1.1).aestronglyMeasurable
      (.of_forall (Density.norm_stepOptFactor_le W hσ hpos hB p.1.1)))

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

variable {f₀} in
/-- **The factor carried along a run is bounded by the bound of the initial factor** ([WL]
`prop:step-identity`: `⟨F⟩` is an expectation of `F`), for a positive `ϱ₀`, as long as the step
data of the run carry bounded factors (`Density.StepData.FactorHyp`; `RunData.norm_nextFactor_le`
at every step). -/
theorem norm_carriedFactor_le (h₀ : ϱ₀.toDensityExpansion.IsPositive)
    {W₀ : ∀ i, (ϱ₀.term i).Field → ℂ} (hW₀ : ∀ i, Measurable (W₀ i)) {B : ℝ}
    (hB : ∀ i x, ‖W₀ i x‖ ≤ B) :
    ∀ (n : ℕ) (h : n ≤ C.k),
      (∀ j (hj : j < n), ∀ σ ∈ 𝔇.stepData (𝔇.runForm f₀ a j (hj.le.trans h)) (hj.trans_le h),
        σ.FactorHyp) →
      ∀ i x, ‖(𝔇.carriedFactor f₀ a W₀ hW₀ n h).1 i x‖ ≤ B
  | 0, _, _ => hB
  | n + 1, _, hyp =>
    𝔇.norm_nextFactor_le (hyp n n.lt_succ_self) (𝔇.isPositive_run f₀ a h₀ n _)
      (norm_carriedFactor_le h₀ hW₀ hB n _ fun j hj ↦ hyp j (hj.trans n.lt_succ_self)) _

variable {f₀} in
/-- **The terms of a run are invariant under the gauge transformations of their labels** (Core,
`lem:step-term`, `thm:inductive`; [WL] `prop:step-identity`), with the carried factor, if those of
`ϱ₀` are with a bounded factor `W₀`, for a positive `ϱ₀` with spaced labels, local states and no
outer variables, as long as the step data carry bounded factors, in the setting of `thm:minimiser`,
and the terms of the densities `F T ϱ_j` are terms of fresh densities. -/
theorem exists_isRunInvariant_run {W₀ : ∀ i, (ϱ₀.term i).Field → ℂ} (hW₀ : ∀ i, Measurable (W₀ i))
    (hf : ∀ i, ∃ b : (f₀ i).GaugeAction, b.IsRunInvariant (W₀ i)) {B : ℝ}
    (hB : ∀ i x, ‖W₀ i x‖ ≤ B) (hl : ∀ i, (f₀ i).StateLocal)
    (h₀ : ∀ i x, (ϱ₀.term i).outerVariables x = 0)
    (hℓ : ∀ i, (ϱ₀.term i).label.IsSpaced) (hpos : ϱ₀.toDensityExpansion.IsPositive) :
    ∀ (n : ℕ) (h : n ≤ C.k),
      (∀ j (hj : j < n), ∀ σ ∈ 𝔇.stepData (𝔇.runForm f₀ a j (hj.le.trans h)) (hj.trans_le h),
        σ.FactorHyp) →
      (∀ j < n, 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc) →
      (∀ j (hj : j < n), (𝔇.fresh (𝔇.runForm f₀ a j (hj.le.trans h)) (hj.trans_le h)
        (a j)).IsIntegratedOutSetting (𝔇.op (j + 1))
          (𝔇.oldComponents _ (hj.trans_le h) (𝔇.runMarks f₀ a j (hj.le.trans h)) (a j))
          (𝔇.c.stageNumbers (𝔇.run f₀ a j (hj.le.trans h)).couplings.coupling) 𝔇.s 𝔇.c) →
      ∀ i, ∃ b : (𝔇.runForm f₀ a n h i).GaugeAction,
        b.IsRunInvariant ((𝔇.carriedFactor f₀ a W₀ hW₀ n h).1 i)
  | 0, _, _, _, _ => hf
  | n + 1, _, hσ, hS, hT =>
    exists_isRunInvariant_nextForm
      (exists_isRunInvariant_run hW₀ hf hB hl h₀ hℓ hpos n _
        (fun j hj ↦ hσ j (hj.trans n.lt_succ_self)) (fun j hj ↦ hS j (hj.trans n.lt_succ_self))
        fun j hj ↦ hT j (hj.trans n.lt_succ_self))
      (𝔇.carriedFactor f₀ a W₀ hW₀ n _).2
      (𝔇.norm_carriedFactor_le a hpos hW₀ hB n _ fun j hj ↦ hσ j (hj.trans n.lt_succ_self))
      (𝔇.stateLocal_runForm f₀ a hl n _) (𝔇.outerVariables_run_eq_zero f₀ h₀ a n _)
      (𝔇.isSpaced_label_run f₀ hℓ a n _) (𝔇.isPositive_run f₀ a hpos n _)
      (hσ n n.lt_succ_self) (hS n n.lt_succ_self) (hT n n.lt_succ_self)

end RunData

end WilsonLoop

end CoreLean
