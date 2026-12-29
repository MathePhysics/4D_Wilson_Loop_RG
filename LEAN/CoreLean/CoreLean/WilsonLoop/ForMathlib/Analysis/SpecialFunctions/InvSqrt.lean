module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Inverse square roots and the logarithm of an inverse square

A coupling `g` and the inverse square `x = g⁻²` determine each other by `g = (√x)⁻¹`.  This file
collects facts used to pass between them: the logarithm of `g⁻²` is positive for `0 < g < 1` and
decreases with `g`, and an inequality `z ≤ c² y` between inverse squares gives `(√y)⁻¹ ≤ c (√z)⁻¹`
between the couplings.

## Main statements

* `Real.log_zpow_neg_two`: `log g⁻² = -2 log g`.
* `Real.log_zpow_neg_two_pos`: `0 < log g⁻²` for `0 < g < 1`.
* `Real.log_zpow_le_log_zpow_of_nonpos`: `log y ^ n ≤ log x ^ n` for `0 < x ≤ y` and `n ≤ 0`.
* `Real.inv_sqrt_le_mul_inv_sqrt`: `(√y)⁻¹ ≤ c (√z)⁻¹` if `z ≤ c² y`.
-/

@[expose] public section

namespace Real

/-- `log g⁻² = -2 log g`. -/
theorem log_zpow_neg_two (g : ℝ) : log (g ^ (-2 : ℤ)) = -2 * log g := by
  rw [log_zpow]
  push_cast
  ring

/-- `log g⁻² > 0` for `0 < g < 1`. -/
theorem log_zpow_neg_two_pos {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : 0 < log (g ^ (-2 : ℤ)) :=
  log_pos (one_lt_zpow_of_neg₀ hg hg1 (by norm_num))

/-- `log (y ^ n) ≤ log (x ^ n)` for `0 < x ≤ y` and an integer `n ≤ 0`. -/
theorem log_zpow_le_log_zpow_of_nonpos {n : ℤ} (hn : n ≤ 0) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log (y ^ n) ≤ log (x ^ n) := by
  rw [log_zpow, log_zpow]
  exact mul_le_mul_of_nonpos_left (log_le_log hx hxy) (Int.cast_nonpos.2 hn)

/-- `(√y)⁻¹ ≤ c (√z)⁻¹` if `z ≤ c² y`, for `y, z > 0` and `c ≥ 0`. -/
theorem inv_sqrt_le_mul_inv_sqrt {y z c : ℝ} (hy : 0 < y) (hz : 0 < z) (hc : 0 ≤ c)
    (h : z ≤ c ^ 2 * y) : (√y)⁻¹ ≤ c * (√z)⁻¹ := by
  have h1 : √z ≤ √y * c := by
    rw [← sqrt_sq hc, ← sqrt_mul hy.le]
    exact sqrt_le_sqrt (by linarith)
  rw [← div_eq_mul_inv, le_div_iff₀ (sqrt_pos.2 hz), inv_mul_le_iff₀ (sqrt_pos.2 hy)]
  exact h1

end Real
