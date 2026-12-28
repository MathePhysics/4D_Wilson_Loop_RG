module

public import CoreLean.WilsonLoop.Core.FreshRIntegrals
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.OperationNumbers
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates

/-!
# The hypotheses of `lem:r-integrals` along the runs of the construction

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-integrals`): "Each
operation of the construction preserves the integral of a density: … the `𝐑`-operation does, for
complex measures as well, by Core, `lem:r-integrals`".  The Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`, `thm:inductive`(i)) applies `lem:r-integrals` to the fresh densities
`F_{n+1} T ϱ_n` of the construction.

This file proves that the terms of these densities satisfy the hypotheses of the lemma
(`TubeSetting.HasRIntegralsSteps`) along every history of a tube with run data and the numbers of
the operation, and hence the identity of [WL] `eq:two-integrals` at the stopping step for every
construction of [WL] (`ZeroCouplingSetting.WLConstruction.hasStoppingValue`).  The hypotheses come
from the following.

* The integrals, the stage fields, the fresh tests and the measurability of the weights of the boxes
  are those of `F_{n+1} T ϱ_n` as a density whose old components the operation integrates out
  (`TubeSetting.isIntegratedOutSetting_fresh_historyDensity`).
* The decomposition of `lem:r-decomposition` holds in the setting of the minimisers
  (`thm:minimiser`), the minimiser of the boxes being measurable
  (`Label.IsBoxWeightMeasurable.isBoxMeasurable`).
* The invariance under the stages (`lem:stage-invariance`(ii)) comes from the actions with which
  the terms of the run are invariant (`Density.exists_isRunInvariant_stepOptComponentForm`).
* The normalisations of the boxes do not vanish where the operation tests do not
  (`prop:box-denominator`, `IsOperationNumbers.boxNormaliser_ne_zero`, through
  `CoreTerm.isBoxTested_toBlock`).

## Main statements

* `ParameterConstants.TubeSetting.hasRIntegralsSteps`: the hypotheses of `lem:r-integrals` along
  the run of a history.
* `ZeroCouplingSetting.WLConstruction.hasStoppingValue`: [WL] `eq:two-integrals` at the stopping
  step: the number `∫ N_{K'} / (Z_K ∏ᵢ κ)` of the run of the target is `W_K(𝒞)`.

## References

* [WL] `sec:two-integrals`, `eq:two-integrals`, `thm:stopping-identity`.
* Core `lem:r-integrals`, `lem:stage-invariance`, `prop:box-denominator`, `thm:inductive`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}

/-- **The terms of `F_{n+1} T ϱ^h_n` are invariant under the groups of their stages** (Core
`lem:stage-invariance`(ii)), in every set of components: the terms of the run have actions of the
groups of their labels with which they are invariant (`exists_isRunInvariant_historyForm`), the step
keeps them (`Density.exists_isRunInvariant_stepOptComponentForm`), and the groups of the stages act
through that of the label (`GaugeAction.IsRunInvariant.isStagesGaugeInvariant`).

This is `isStagesGaugeInvariant_fresh_numeratorDensity` without the observable `W`. -/
theorem isStagesGaugeInvariant_fresh_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (p : (𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).Index) (X) :
    ((𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).term p).IsStagesGaugeInvariant
      (𝔇.op (n + 1)) X := by
  have hℓ := S.isSpaced_label_historyDensity 𝔇 β x n hn.le
  obtain ⟨_, ha⟩ := Density.exists_isRunInvariant_stepOptComponentForm
    (S.exists_isRunInvariant_historyForm 𝔇 β x (fun _ ↦ 1) measurable_const hR hop hx hn.le
      (fun j hj ↦ hnum j hj.le) ⟨1, fun _ ↦ norm_one.le⟩ fun _ _ ↦ rfl)
    (S.measurable_carriedLoop 𝔇 β x _ measurable_const n hn.le)
    (S.stateLocal_historyForm 𝔇 β x n hn.le) (fun i ↦ (hℓ i).separated)
    (hnum n le_rfl).minimiserSetting (historyCoeff β x n)
    (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum)
    (fun _ hσ ↦ 𝔇.componentForm_eq_of_mem_stepData hσ) p
  exact ha.isStagesGaugeInvariant (Density.isSpaced_label_stepOpt hℓ _ p).isolatedRelics _ X

/-- **The terms of the run of a history satisfy the hypotheses of `lem:r-integrals`** (Core,
`lem:r-integrals`, `thm:inductive`(i); [WL] `sec:two-integrals`: the `𝐑`-operation preserves the
integral "for complex measures as well"): for run data of the tube with the numbers of the
operation, along every history, at every order `n < k` at which the numbers of the steps below `n`
satisfy the Core's hypotheses, the terms of `F_{n+1} T ϱ^h_n` do, at every choice of the
orientations (`HasRIntegralsSteps`).

The terms are integrated out by the operation (`isIntegratedOutSetting_fresh_historyDensity`), are
invariant under the stages (`isStagesGaugeInvariant_fresh_historyDensity`), and the normalisations
of their boxes do not vanish where the tests of `prop:box-denominator` do not
(`IsOperationNumbers.boxNormaliser_ne_zero`); `Density.IsIntegratedOutSetting.isRIntegralsSetting`
assembles them. -/
theorem hasRIntegralsSteps (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) : S.HasRIntegralsSteps 𝔇 β x := fun n hn hnum ↦
  (S.isIntegratedOutSetting_fresh_historyDensity 𝔇 β x hR hop hx hn hnum).isRIntegralsSetting
    𝔇.hL (hnum n le_rfl).minimiserSetting
    (fun p ↦ isStagesGaugeInvariant_fresh_historyDensity hR hop hx hn hnum p _)
    fun _ _ _ hX _ hV R ↦ by
      rw [S.coupling_historyDensity] at hV ⊢
      exact hop.boxNormaliser_ne_zero hR hx hn hX hV R

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

variable {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
  {w : P.WLConstruction T}

open ParameterConstants.TubeSetting in
/-- **[WL] `eq:two-integrals` at the stopping step: the number of the identity is `W_K(𝒞)`** ([WL],
the proof of `thm:stopping-identity`: "`Z_K(𝒞) = ∫ N_{K'}` … `∑_ℓ Z_ℓ = ∫ ϱ_{K'} = Z_K` … Dividing
by `Z_K` and by this number, and using `eq:two-integrals` and `def:renormalised-expectation`"), for
every construction of [WL] (`HasStoppingValue`): at every torus size and level with `m_T + q ≥ 1`,
every `ḡ`, `K ≥ j_q` and ensemble `𝒞`.  The hypotheses of `lem:r-integrals` along the run of the
target (`hasRIntegralsSteps`) discharge those of `stoppingValue_eq_renormExpect`. -/
theorem hasStoppingValue [ConnectedSpace G.carrier] : w.HasStoppingValue :=
  fun _ _ hmq _ hg hle _ hK E ↦ stoppingValue_eq_renormExpect w hg hle hmq hK E <|
    hasRIntegralsSteps (w.runFamily.isRunData _) (isOperationNumbers_levelTubeSetting _ hmq)
      (isHistory_levelTubeSetting _)

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
