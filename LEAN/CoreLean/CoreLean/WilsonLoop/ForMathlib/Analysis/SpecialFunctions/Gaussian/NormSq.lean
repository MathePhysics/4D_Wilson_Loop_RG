module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian `e^{-b‖v‖²}` on a finite-dimensional inner product space

Mathlib computes `∫ e^{-b‖v‖²} dv = (π/b)^{dim V/2}` on a finite-dimensional real inner product
space `V` with its Lebesgue measure (`GaussianFourier.integral_rexp_neg_mul_sq_norm`).  This file
adds the integrability of the Gaussian, the value in the form `√(π/b)^{dim V}` with a natural
power, and the value of its lower integral, which is what bounds of integrals of functions with
values in `[0, ∞]` use.

## Main statements

* `GaussianFourier.integral_rexp_neg_mul_sq_norm_eq_sqrt_pow`: `∫ e^{-b‖v‖²} dv = √(π/b)^{dim V}`.
* `GaussianFourier.integrable_rexp_neg_mul_sq_norm`: `v ↦ e^{-b‖v‖²}` is integrable for `b > 0`.
* `GaussianFourier.lintegral_ofReal_rexp_neg_mul_sq_norm`:
  `∫⁻ e^{-b‖v‖²} dv = √(π/b)^{dim V}`.

## Implementation notes

A Mathlib candidate, next to `GaussianFourier.integral_rexp_neg_mul_sq_norm`.
-/

@[expose] public section

open MeasureTheory

namespace GaussianFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {b : ℝ}

/-- **The Gaussian integral with a natural power**: `∫ e^{-b‖v‖²} dv = √(π/b)^{dim V}` for
`b > 0` (`integral_rexp_neg_mul_sq_norm`). -/
theorem integral_rexp_neg_mul_sq_norm_eq_sqrt_pow (hb : 0 < b) :
    ∫ v : V, Real.exp (-b * ‖v‖ ^ 2) = Real.sqrt (Real.pi / b) ^ Module.finrank ℝ V := by
  rw [integral_rexp_neg_mul_sq_norm hb, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

/-- **The Gaussian `e^{-b‖v‖²}` is integrable** for `b > 0`: its integral is positive. -/
theorem integrable_rexp_neg_mul_sq_norm (hb : 0 < b) :
    Integrable fun v : V ↦ Real.exp (-b * ‖v‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rexp_neg_mul_sq_norm_eq_sqrt_pow hb]
  exact pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'

/-- **The lower integral of the Gaussian**: `∫⁻ e^{-b‖v‖²} dv = √(π/b)^{dim V}` for `b > 0`. -/
theorem lintegral_ofReal_rexp_neg_mul_sq_norm (hb : 0 < b) :
    ∫⁻ v : V, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / b) ^ Module.finrank ℝ V) := by
  rw [← integral_rexp_neg_mul_sq_norm_eq_sqrt_pow hb,
    ofReal_integral_eq_lintegral_ofReal (integrable_rexp_neg_mul_sq_norm hb)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]

end GaussianFourier
