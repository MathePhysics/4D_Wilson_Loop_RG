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
* `Real.exp_neg_posLog_inv_le`: `e^{-log⁺ x⁻¹} ≤ x` for `x > 0`.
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

/-- **`e^{-log⁺ x⁻¹} ≤ x`** for `x > 0`, with equality for `x ≤ 1`: a bound `y ≤ e^{-t}` with
`t ≥ log⁺ x⁻¹` gives `y ≤ x`. -/
theorem exp_neg_posLog_inv_le {x : ℝ} (hx : 0 < x) : exp (-log⁺ x⁻¹) ≤ x := by
  rcases le_total x 1 with h | h
  · rw [posLog_eq_log (by rw [abs_of_pos (inv_pos.2 hx)]; exact one_le_inv_iff₀.2 ⟨hx, h⟩),
      log_inv, neg_neg, exp_log hx]
  · rw [(posLog_eq_zero_iff _).2 (by rw [abs_of_pos (inv_pos.2 hx)]; exact inv_le_one_of_one_le₀ h),
      neg_zero, exp_zero]
    exact h

end Real
