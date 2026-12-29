module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gaussian tails with polynomial prefactors

## Main statement

`Real.eventually_mul_exp_neg_le_of_pow_mul_log_le` gives a sufficient lower bound
on the squared radius for any prescribed positive tolerance.

## Implementation notes

An exponent of at least `(m + 1) log x` leaves one power of `x` to absorb the
coefficient of the polynomial prefactor. The threshold is uniform in the scale.

## References

Core `prop:box-denominator`, “The integral” and “The extension”.
-/

@[expose] public section

open Filter

namespace Real

/-- A Gaussian tail with prefactor at most `A x^m` and scale `c x^n` is small
above a squared radius of order `c x^n log x` (Core `prop:box-denominator`).
The threshold on `x` is independent of the positive scale factor `c`. -/
theorem eventually_mul_exp_neg_le_of_pow_mul_log_le (m n : ℕ) (A : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ c t ρ : ℝ, 0 < c → t ≤ A * x ^ m →
      (m + 1 : ℝ) * c * x ^ n * log x ≤ ρ ^ 2 →
      t * exp (-(ρ ^ 2 / (c * x ^ n))) ≤ η := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (A / η)]
    with x hx hA c t ρ hc ht hρ
  have hy : (m + 1 : ℝ) * log x ≤ ρ ^ 2 / (c * x ^ n) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) hρ
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  calc
    t ≤ A * x ^ m := ht
    _ ≤ x * η * x ^ m := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hA) (by positivity)
    _ = η * exp ((m + 1 : ℝ) * log x) := by
      rw [add_mul, one_mul, exp_add, exp_nat_mul, exp_log hx]
      ring
    _ ≤ η * exp (ρ ^ 2 / (c * x ^ n)) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hy) hη.le

end Real
