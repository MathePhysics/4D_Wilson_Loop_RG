module

public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-!
# Exponentially tilted measures: scaling, transport, and the normalisation by a lower integral

Three facts on `MeasureTheory.Measure.tilted` which Mathlib lacks:

* the tilted measure does not see a scaling of the base measure by a finite nonzero constant
  (`MeasureTheory.Measure.tilted_smul_measure`), so that a measure tilted from a Haar measure does
  not depend on the normalisation of the Haar measure;
* tilting commutes with measurable equivalences (`MeasureTheory.Measure.map_tilted`);
* for an a.e.-measurable `f`, `μ.tilted f` is the measure with the density `e^f / ∫⁻ e^f`
  (`MeasureTheory.Measure.tilted_eq_withDensity_div_lintegral`), with no integrability
  hypothesis: when `e^f` is not integrable both sides vanish.  This is the form in which the
  normalised densities are often written, e.g. upstream's
  `CoreLean.WalkLocal.retainedFluctuation_normalized_gaussian`.

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Tilted.lean`.
-/

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}

/-- **Tilting does not see a scaling of the base measure** by a finite nonzero constant. -/
theorem tilted_smul_measure {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (f : α → ℝ) :
    (c • μ).tilted f = μ.tilted f := by
  simp only [Measure.tilted, integral_smul_measure, withDensity_smul_measure, smul_eq_mul,
    ← withDensity_smul' _ _ hc]
  congr 1
  funext x
  have hc' : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc0, hc⟩
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal hc,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_div_assoc', mul_comm c.toReal,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, mul_comm c.toReal, mul_div_mul_right _ _ hc']

/-- **Tilting commutes with measurable equivalences.** -/
theorem map_tilted (e : α ≃ᵐ β) (f : β → ℝ) :
    (μ.tilted (f ∘ e)).map e = (μ.map e).tilted f := by
  ext s hs
  rw [map_apply e.measurable hs, tilted_apply' _ _ (e.measurable hs), tilted_apply' _ _ hs,
    integral_map_equiv, e.restrict_map, lintegral_map_equiv]
  rfl

/-- **The tilted measure is the measure with the density `e^f / ∫⁻ e^f`**, for an a.e.-measurable
`f`; when `e^f` is not integrable, the lower integral is `∞` and both sides vanish. -/
theorem tilted_eq_withDensity_div_lintegral {f : α → ℝ} (hf : AEMeasurable f μ) :
    μ.tilted f = μ.withDensity fun x ↦
      ENNReal.ofReal (Real.exp (f x)) / ∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have : NeZero μ := ⟨hμ⟩
  by_cases hi : Integrable (fun x ↦ Real.exp (f x)) μ
  · have hZ := integral_exp_pos hi
    rw [Measure.tilted, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    simp_rw [ENNReal.ofReal_div_of_pos hZ]
  · have hinf : ∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂μ = ∞ := by
      by_contra h
      refine hi ⟨(Real.measurable_exp.comp_aemeasurable hf).aestronglyMeasurable, ?_⟩
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        lt_top_iff_ne_top] using h
    simp [hinf, tilted_of_not_integrable hi]

end MeasureTheory.Measure
