module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The positive part of the logarithm of reciprocals

Bounds of `log⁺ x⁻¹`, the size of the logarithm of a small positive number, for a minimum and for
a number times a decaying exponential.  They bound a threshold `C (1 + log⁺ γ⁻¹)` at a number `γ`
which is chosen as a minimum of several smallness conditions.

## Main statements

* `Real.posLog_inv_min_le`: `log⁺ (min a b)⁻¹ ≤ log⁺ a⁻¹ + log⁺ b⁻¹`.
* `Real.posLog_inv_mul_exp_neg_le`: `log⁺ (c e^{-x})⁻¹ ≤ log⁺ c⁻¹ + x` for `x ≥ 0`.
-/

@[expose] public section

namespace Real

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

end Real
