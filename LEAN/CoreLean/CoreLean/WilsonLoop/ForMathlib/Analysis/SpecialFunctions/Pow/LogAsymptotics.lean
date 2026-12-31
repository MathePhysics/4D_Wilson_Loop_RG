module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A power times an affine function of the logarithm against a larger power

For `q < p`, `x^q (a + b log x) = o(x^p)` as `x → ∞`: the logarithm costs less than any positive
power.  In the Supplement this is the threshold "since `p > 4r + 1` the remaining exponent is at
most `-c_⋆ ℓ^p` for sufficiently small coupling" of the proof of `eq:excess-tests`, where the
logarithmic cost `C ℓ^{4r+1}(1 + log ℓ)` is absorbed by half of the gain `c_⋆ ℓ^p`.

## Main statements

* `Real.isLittleO_const_add_mul_log_rpow_atTop`: `a + b log x = o(x^r)` for `r > 0`.
* `Real.isLittleO_rpow_mul_const_add_mul_log_atTop`: `x^q (a + b log x) = o(x^p)` for `q < p`.
* `Real.eventually_mul_rpow_mul_one_add_log_le`: `C x^q (1 + log x) ≤ c x^p / 2` for all large
  `x`, if `q < p` and `c > 0`.

Mathlib candidate, for `Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean`.
-/

@[expose] public section

open Filter Asymptotics

namespace Real

/-- **An affine function of the logarithm is below every positive power**:
`a + b log x = o(x^r)` as `x → ∞`, for `r > 0` (`isLittleO_log_rpow_atTop`). -/
theorem isLittleO_const_add_mul_log_rpow_atTop (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun x ↦ a + b * log x) =o[atTop] fun x ↦ x ^ r :=
  (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hr)))).add
    ((isLittleO_log_rpow_atTop hr).const_mul_left b)

/-- **A power times an affine function of the logarithm against a larger power**:
`x^q (a + b log x) = o(x^p)` as `x → ∞`, for `q < p`. -/
theorem isLittleO_rpow_mul_const_add_mul_log_atTop (a b : ℝ) {p q : ℝ} (hqp : q < p) :
    (fun x ↦ x ^ q * (a + b * log x)) =o[atTop] fun x ↦ x ^ p := by
  refine ((isBigO_refl (fun x : ℝ ↦ x ^ q) atTop).mul_isLittleO
    (isLittleO_const_add_mul_log_rpow_atTop a b (sub_pos.2 hqp))).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← rpow_add hx, add_sub_cancel]

/-- **Half of a larger power absorbs a logarithmic cost**: for `q < p`, `c > 0` and every `C`,
`C x^q (1 + log x) ≤ c x^p / 2` for all large `x`.  The exponents are arbitrary reals.

This is the threshold at the end of the proof of Supplement `eq:excess-tests`, at `q = 4r + 1` and
`p = p_⋆`. -/
theorem eventually_mul_rpow_mul_one_add_log_le (C : ℝ) {p q c : ℝ} (hqp : q < p) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, C * x ^ q * (1 + log x) ≤ c * x ^ p / 2 := by
  filter_upwards [((isLittleO_rpow_mul_const_add_mul_log_atTop 1 1 hqp).const_mul_left C).bound
    (half_pos hc), eventually_ge_atTop 0] with x hx hx0
  rw [norm_of_nonneg (rpow_nonneg hx0 p), one_mul, ← mul_assoc] at hx
  calc C * x ^ q * (1 + log x) ≤ ‖C * x ^ q * (1 + log x)‖ := le_norm_self _
    _ ≤ c / 2 * x ^ p := hx
    _ = c * x ^ p / 2 := by ring

end Real
