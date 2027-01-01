module

public import CoreLean.WilsonLoop.ForMathlib.Probability.NearGaussianIntegral

/-!
# The logarithm of an exponential integral under a bounded change of the exponent

## Main statements

* `MeasureTheory.abs_log_integral_exp_sub_le`: `|log ∫ e^f - log ∫ e^g| ≤ D` if `|f - g| ≤ D`
  almost everywhere.

## Implementation notes

The measure is arbitrary but nonzero.  For an integral over a set, apply the statement to the
restricted measure.  The one-sided comparison is `MeasureTheory.log_integral_exp_mono_ae`.
-/

public section

open Real

namespace MeasureTheory

/-- **The logarithm of `∫ e^f` is Lipschitz in the exponent** for the supremum norm: if
`|f - g| ≤ D` almost everywhere, then `|log ∫ e^f - log ∫ e^g| ≤ D`. -/
theorem abs_log_integral_exp_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    {f g : Ω → ℝ} {D : ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ)
    (hg : Integrable (fun x ↦ exp (g x)) μ) (h : ∀ᵐ x ∂μ, |f x - g x| ≤ D) :
    |log (∫ x, exp (f x) ∂μ) - log (∫ x, exp (g x) ∂μ)| ≤ D := by
  have bound {f g : Ω → ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ)
      (hg : Integrable (fun x ↦ exp (g x)) μ) (h : ∀ᵐ x ∂μ, f x ≤ D + g x) :
      log (∫ x, exp (f x) ∂μ) ≤ D + log (∫ x, exp (g x) ∂μ) := by
    have hDg : Integrable (fun x ↦ exp (D + g x)) μ := by
      simpa only [exp_add] using hg.const_mul (exp D)
    refine (log_integral_exp_mono_ae hf hDg h).trans_eq ?_
    simp only [exp_add]
    rw [integral_const_mul, log_mul (exp_pos D).ne' (integral_exp_pos hg).ne', log_exp]
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (bound hf hg ?_),
    sub_le_iff_le_add.2 (bound hg hf ?_)⟩
  · filter_upwards [h] with x hx
    linarith only [(abs_le.1 hx).2]
  · filter_upwards [h] with x hx
    linarith only [(abs_le.1 hx).1]

end MeasureTheory
