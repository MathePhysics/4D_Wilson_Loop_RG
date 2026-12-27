module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The positive part of the logarithm of reciprocals

Bounds of `log⁺ x⁻¹`, the size of the logarithm of a small positive number, for a minimum and for
a number times a decaying exponential.  They bound a threshold `C (1 + log⁺ γ⁻¹)` at a number `γ`
which is chosen as a minimum of several smallness conditions.

## Main statements

* `Real.exp_posLog`: `exp (log⁺ x) = max 1 |x|`.
* `Real.posLog_inv_le_posLog_inv`: `x ↦ log⁺ x⁻¹` is antitone on the positive numbers.
* `Real.posLog_inv_min_le`: `log⁺ (min a b)⁻¹ ≤ log⁺ a⁻¹ + log⁺ b⁻¹`.
* `Real.posLog_inv_mul_exp_neg_le`: `log⁺ (c e^{-x})⁻¹ ≤ log⁺ c⁻¹ + x` for `x ≥ 0`.
* `Real.exp_neg_posLog_inv_le`: `e^{-log⁺ x⁻¹} ≤ x` for `x > 0`.
-/

@[expose] public section

namespace Real

/-- **`exp (log⁺ x) = max 1 |x|`.** -/
@[simp]
theorem exp_posLog (x : ℝ) : exp (log⁺ x) = max 1 |x| := by
  rw [← posLog_abs, posLog_eq_log_max_one (abs_nonneg x),
    exp_log (one_pos.trans_le (le_max_left _ _))]

/-- **`log⁺ y⁻¹ ≤ log⁺ x⁻¹` for `0 < x ≤ y`**: the size `log⁺ x⁻¹` of the logarithm of a small
number decreases with the number. -/
theorem posLog_inv_le_posLog_inv {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log⁺ y⁻¹ ≤ log⁺ x⁻¹ :=
  posLog_le_posLog (by linarith [inv_pos.2 (hx.trans_le hxy)]) (inv_anti₀ hx hxy)

/-- **`log⁺ (min a b)⁻¹ ≤ log⁺ a⁻¹ + log⁺ b⁻¹`**. -/
theorem posLog_inv_min_le (a b : ℝ) :
    log⁺ (min a b)⁻¹ ≤ log⁺ a⁻¹ + log⁺ b⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right posLog_nonneg
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left posLog_nonneg

/-- **`log⁺ (c e^{-x})⁻¹ ≤ log⁺ c⁻¹ + x`** for `x ≥ 0`. -/
theorem posLog_inv_mul_exp_neg_le (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    log⁺ (c * exp (-x))⁻¹ ≤ log⁺ c⁻¹ + x := by
  rw [mul_inv, ← exp_neg, neg_neg]
  refine posLog_mul.trans_eq (congrArg _ ?_)
  rw [posLog_eq_log (by rw [abs_of_pos (exp_pos x)]; exact one_le_exp hx), log_exp]

/-- **`e^{-log⁺ x⁻¹} ≤ x`** for `x > 0`, with equality for `x ≤ 1`: a bound `y ≤ e^{-t}` with
`t ≥ log⁺ x⁻¹` gives `y ≤ x`. -/
theorem exp_neg_posLog_inv_le {x : ℝ} (hx : 0 < x) : exp (-log⁺ x⁻¹) ≤ x := by
  rw [exp_neg, exp_posLog, abs_of_pos (inv_pos.2 hx)]
  exact (inv_anti₀ (inv_pos.2 hx) (le_max_right _ _)).trans_eq (inv_inv x)

end Real
