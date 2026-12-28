module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

/-!
# The change of a sum under an exponential factor

## Main statements

* `Complex.norm_exp_mul_add_sub_le`: `|e^z (f + s) - f| ≤ e^{I + r} - 1` for `|z| ≤ r`, `|f| ≤ 1`
  and `|s| ≤ e^I - 1`.
-/

@[expose] public section

/-- `|e^z (f + s) - f| ≤ e^{I + r} - 1` for `|z| ≤ r`, `|f| ≤ 1` and `|s| ≤ e^I - 1`. -/
theorem Complex.norm_exp_mul_add_sub_le {z f s : ℂ} {r I : ℝ} (hz : ‖z‖ ≤ r) (hf : ‖f‖ ≤ 1)
    (hs : ‖s‖ ≤ Real.exp I - 1) : ‖exp z * (f + s) - f‖ ≤ Real.exp (I + r) - 1 := by
  have h1 : ‖exp z - 1‖ ≤ Real.exp r - 1 := by
    have h := norm_exp_sub_sum_le_exp_norm_sub_sum z 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at h
    exact h.trans (sub_le_sub_right (Real.exp_le_exp.2 hz) 1)
  have h2 : ‖exp z‖ ≤ Real.exp r := (norm_exp_le_exp_norm z).trans (Real.exp_le_exp.2 hz)
  calc ‖exp z * (f + s) - f‖ = ‖(exp z - 1) * f + exp z * s‖ := by ring_nf
    _ ≤ (Real.exp r - 1) * 1 + Real.exp r * (Real.exp I - 1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h1 hf (norm_nonneg _) ((norm_nonneg _).trans h1))
          (mul_le_mul h2 hs (norm_nonneg _) (Real.exp_pos _).le)
    _ = Real.exp (I + r) - 1 := by rw [Real.exp_add]; ring
