module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bochner integration against a nonnegative real density

## Main results

* `MeasureTheory.integrable_withDensity_ofReal_iff` characterises integrability for the
  weighted measure by integrability of the pointwise scalar product.
* `MeasureTheory.integral_withDensity_ofReal_eq_integral_smul` identifies the two integrals.

## Implementation notes

These are real-density versions of the formulas for `withDensity` in
`Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean` and
`Mathlib/MeasureTheory/Function/L1Space/Integrable.lean`. Almost everywhere nonnegativity
allows us to recover the original weight after conversion through `ℝ≥0∞`.
-/

public section

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {w : α → ℝ}

private theorem toReal_ofReal_smul_ae_eq (hw : 0 ≤ᵐ[μ] w) (g : α → E) :
    (fun x ↦ (ENNReal.ofReal (w x)).toReal • g x) =ᵐ[μ] fun x ↦ w x • g x := by
  filter_upwards [hw] with x hx
  rw [ENNReal.toReal_ofReal hx]

/-- Integrability against a nonnegative real density is equivalent to integrability of
the weighted function for the original measure. -/
theorem integrable_withDensity_ofReal_iff (hw : 0 ≤ᵐ[μ] w) (hm : AEMeasurable w μ)
    {g : α → E} :
    Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) ↔
      Integrable (fun x ↦ w x • g x) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (toReal_ofReal_smul_ae_eq hw g)

/-- The Bochner integral against a nonnegative real density equals the integral of
the weighted function, even in the nonintegrable case. -/
theorem integral_withDensity_ofReal_eq_integral_smul (hw : 0 ≤ᵐ[μ] w) (hm : AEMeasurable w μ)
    (g : α → E) :
    (∫ x, g x ∂μ.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, w x • g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (toReal_ofReal_smul_ae_eq hw g)

end MeasureTheory
