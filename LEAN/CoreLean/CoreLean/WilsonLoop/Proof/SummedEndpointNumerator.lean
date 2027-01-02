module

public import CoreLean.WilsonLoop.Proof.SummedEndpointHistory
public import CoreLean.WilsonLoop.Proof.HistoryTermBound
public import CoreLean.WilsonLoop.Proof.SummedHistoryNumerator

/-!
# Numerators of histories from a summed endpoint family

## Main statement

`IsSummedEndpointFamily.numeratorBoundWith_historyStoppingTerms` bounds the integrated numerator
of each history key by its mass times the bound of [WL] `lem:term-bound`. The hypothesis on the
support concerns the loop of the given summed family. The conclusion concerns the carried loop
integrated over the terms with that key, including keys of mass zero.

## Implementation notes

The retained marks determine the history by descent, including the past of components of the
second class. We pass from the sums with these marks to the sums for each history key before
dividing both loops by the common normalisation. Only the last region must agree with the label
to split the total history volume over its components.

## References

* Supplement `S-prop:ensemble-operation`(ii), `S-def:matched-terms`(iii).
* [WL] `eq:term-expectation`, `thm:stopping-identity`, `eq:history-quantities`, `lem:term-bound`,
  `lem:old-component`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

open Finset

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}

section History

variable (Z : PC.ChainRunSetting G P eMc O Hc) {q : ℕ}
  (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
  (n : ℕ) (hn : n ≤ Z.k) (κ₀ : ℂ)
  (D : Z.setting.StoppingTermsData Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
    (Z.setting.measurable_ensembleObservable hq E) n hn κ₀)

/-- The terms of the ensemble grouped by label and history ([WL] `lem:old-component`). -/
abbrev historyStoppingTerms :=
  Z.setting.historyStoppingTerms Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
    (Z.setting.measurable_ensembleObservable hq E) n hn κ₀
    (Z.setting.totalMass_historyDensity_ne_top _ _ _ Z.isRunData Z.isOperationNumbers
      Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)))
    ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩ D

/-- Component histories of the ensemble by descent ([WL] `eq:history-quantities`). -/
abbrev descentHistory : (Z.historyStoppingTerms hq E n hn κ₀ D).ComponentHistory :=
  Z.setting.descentHistory Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
    (Z.setting.measurable_ensembleObservable hq E) n hn κ₀
    (Z.setting.totalMass_historyDensity_ne_top _ _ _ Z.isRunData Z.isOperationNumbers
      Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)))
    ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩ D

end History

variable {Z : PC.ChainRunSetting G P eMc O Hc} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
  {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {hG : G.LieInput}
  {κ₀ : ℂ} {n : ℕ} {hn : n ≤ Z.k}

/-- For [WL] `lem:old-component`, assume the sums of Supplement
`prop:ensemble-operation`(ii) and the support bound of [WL] `lem:term-bound` for the
same loop. They suffice for the integrated estimate, independently of the dressed forms. -/
theorem numeratorBoundWith_historyStoppingTerms_of_isSummedLoop
    {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W')
    (D : Z.setting.StoppingTermsData Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn κ₀)
    {B Cw : ℝ} (hw : 0 ≤ Cw)
    (hs : ∀ i y, ((Z.density n hn).term i).integrand y ≠ 0 →
      ‖W' i y / κ₀‖ ≤ Real.exp B *
        Real.exp (Cw * (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn i).historyVolume
          univ)) :
    (Z.historyStoppingTerms hq E n hn κ₀ D).NumeratorBoundWith
      (Z.descentHistory hq E n hn κ₀ D).volume B Cw := by
  refine ⟨?_, hw⟩
  refine Z.setting.norm_termNumerator_historyStoppingTerms_le_of_summed Z.runData Z.run.β Z.run.x
    (Z.setting.ensembleObservable hq E) (Z.setting.measurable_ensembleObservable hq E) n hn κ₀
    _ _ D (isSummedLoop_history_const_of_retainedKey h) ?_
  intro i y hy
  rw [RegionHistory.prod_exp_historyVolume_largeComponents _ _
    (Z.setting.descentRegions_Z_last Z.runData Z.run.β Z.run.x n hn i).symm]
  exact hs i y hy

/-- **The numerator bound for each history key** ([WL] `eq:term-expectation`, `lem:old-component`).
The summed endpoint family is assumed here (expected from Supplement `S-prop:ensemble-operation`(ii)
and [WL] `cor:dressed-every-step`), as is the bound of its own loop `W' / κ₀` where the integrand
is nonzero (expected from [WL] `lem:term-bound`). The exponent uses the total volume by descent
of `eq:history-quantities`. The same constants bound the integrated numerators for any stopping
data `D`, without a pointwise estimate of the carried loop on each separate term. -/
theorem IsSummedEndpointFamily.numeratorBoundWith_historyStoppingTerms
    {F} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (D : Z.setting.StoppingTermsData Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn κ₀)
    {B Cw : ℝ} (hw : 0 ≤ Cw)
    (hs : ∀ i y, ((Z.density n hn).term i).integrand y ≠ 0 →
      ‖W' i y / κ₀‖ ≤ Real.exp B *
        Real.exp (Cw * (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn i).historyVolume
          univ)) :
    (Z.setting.historyStoppingTerms Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn κ₀
        (Z.setting.totalMass_historyDensity_ne_top _ _ _ Z.isRunData Z.isOperationNumbers
          Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)))
        ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩ D).NumeratorBoundWith
        (Z.setting.descentHistory Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
          (Z.setting.measurable_ensembleObservable hq E) n hn κ₀
          (Z.setting.totalMass_historyDensity_ne_top _ _ _ Z.isRunData Z.isOperationNumbers
            Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)))
          ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩ D).volume B Cw :=
  numeratorBoundWith_historyStoppingTerms_of_isSummedLoop h.isSummedLoop D hw hs

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
