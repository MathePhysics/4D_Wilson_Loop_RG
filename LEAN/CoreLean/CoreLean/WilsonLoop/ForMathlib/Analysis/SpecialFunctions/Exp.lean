module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elementary bounds by the exponential

## Main statements

* `Real.sq_le_exp`: `x² ≤ e^x` for `x ≥ 0`.
* `Real.mul_exp_half_le_exp_two_mul`: `x e^{x/2} ≤ e^{2x}` for `x ≥ 0`.
-/

@[expose] public section

namespace Real

/-- `x² ≤ e^x` for `x ≥ 0`: the square of `x ≤ e^{x/2}` (`Real.two_mul_le_exp`). -/
theorem sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ exp x := by
  have h : x ≤ exp (x / 2) := by simpa [mul_div_cancel₀] using two_mul_le_exp (x := x / 2)
  calc x ^ 2 ≤ exp (x / 2) ^ 2 := by gcongr
    _ = exp x := by rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ x two_ne_zero]

/-- `x e^{x/2} ≤ e^{2x}` for `x ≥ 0`: `x ≤ e^x` (`Real.add_one_le_exp`). -/
theorem mul_exp_half_le_exp_two_mul {x : ℝ} (hx : 0 ≤ x) : x * exp (x / 2) ≤ exp (2 * x) :=
  calc x * exp (x / 2) ≤ exp x * exp (x / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp x]) (exp_pos _).le
    _ = exp (x + x / 2) := (exp_add ..).symm
    _ ≤ exp (2 * x) := exp_le_exp.2 (by linarith)

end Real
