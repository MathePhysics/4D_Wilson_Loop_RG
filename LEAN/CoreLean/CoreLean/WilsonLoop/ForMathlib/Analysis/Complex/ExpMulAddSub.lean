module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSeriesTail

/-!
# The change of a sum under an exponential factor

## Main statements

* `Complex.norm_exp_sub_one_le_exp_norm_sub_one`: `|e^z - 1| ≤ e^{|z|} - 1`.
* `Complex.enorm_exp_sub_one_le` bounds the extended norm by `r e^r` for `|z| ≤ r`.
* `Complex.norm_exp_mul_add_sub_le`: `|e^z (f + s) - f| ≤ (e^r - 1) F + e^r S` for `|z| ≤ r`,
  `|f| ≤ F` and `|s| ≤ S`.
* `Complex.norm_exp_mul_add_sub_le_of_norm_le_one`: it is at most `e^{I + r} - 1` for `|f| ≤ 1`
  and `|s| ≤ e^I - 1`.
* `Complex.norm_sub_le_norm_exp_neg_mul_sub_add` bounds `‖B - A‖` in terms of
  `‖exp (-z) * B - A‖` when `‖z‖ ≤ 1`.
-/

public section

namespace Complex

/-- `|e^z - 1| ≤ e^{|z|} - 1`. -/
theorem norm_exp_sub_one_le_exp_norm_sub_one (z : ℂ) : ‖exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  simpa using norm_exp_sub_sum_le_exp_norm_sub_sum z 1

/-- If `‖z‖ ≤ r`, then the extended norm of `exp z - 1` is bounded by `r exp r`. -/
theorem enorm_exp_sub_one_le {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) :
    ‖exp z - 1‖ₑ ≤ ENNReal.ofReal (r * Real.exp r) := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_exp_sub_one_le_exp_norm_sub_one z).trans
    ((sub_le_sub_right (Real.exp_le_exp.mpr h) 1).trans (Real.exp_sub_one_le_mul_exp r)))

/-- `|e^z (f + s) - f| ≤ (e^r - 1) F + e^r S` for `|z| ≤ r`, `|f| ≤ F` and `|s| ≤ S`. -/
theorem norm_exp_mul_add_sub_le {z f s : ℂ} {r F S : ℝ} (hz : ‖z‖ ≤ r) (hf : ‖f‖ ≤ F)
    (hs : ‖s‖ ≤ S) : ‖exp z * (f + s) - f‖ ≤ (Real.exp r - 1) * F + Real.exp r * S := by
  have h1 : ‖exp z - 1‖ ≤ Real.exp r - 1 :=
    (norm_exp_sub_one_le_exp_norm_sub_one z).trans (sub_le_sub_right (Real.exp_le_exp.2 hz) 1)
  have h2 : ‖exp z‖ ≤ Real.exp r := (norm_exp_le_exp_norm z).trans (Real.exp_le_exp.2 hz)
  calc ‖exp z * (f + s) - f‖ = ‖(exp z - 1) * f + exp z * s‖ := by ring_nf
    _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h1 hf (norm_nonneg _) ((norm_nonneg _).trans h1))
          (mul_le_mul h2 hs (norm_nonneg _) (Real.exp_pos _).le)

/-- `|e^z (f + s) - f| ≤ e^{I + r} - 1` for `|z| ≤ r`, `|f| ≤ 1` and `|s| ≤ e^I - 1`. -/
theorem norm_exp_mul_add_sub_le_of_norm_le_one {z f s : ℂ} {r I : ℝ} (hz : ‖z‖ ≤ r)
    (hf : ‖f‖ ≤ 1) (hs : ‖s‖ ≤ Real.exp I - 1) :
    ‖exp z * (f + s) - f‖ ≤ Real.exp (I + r) - 1 :=
  (norm_exp_mul_add_sub_le hz hf hs).trans_eq (by rw [Real.exp_add]; ring)

/-- Removing the factor `exp (-z)` from `B` increases the distance to `A` by at most
`2 ‖z‖ ‖B‖` when `‖z‖ ≤ 1`. This gives a per-word version of [WL] `eq:constant-swap`. -/
theorem norm_sub_le_norm_exp_neg_mul_sub_add {z : ℂ} (hz : ‖z‖ ≤ 1) (A B : ℂ) :
    ‖B - A‖ ≤ ‖exp (-z) * B - A‖ + 2 * ‖z‖ * ‖B‖ := by
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub B (exp (-z) * B) A).trans
    (add_le_add ?_ le_rfl)
  rw [norm_sub_rev, ← sub_one_mul, norm_mul]
  have h := norm_exp_sub_one_le ((norm_neg z).le.trans hz)
  rw [norm_neg] at h
  exact mul_le_mul_of_nonneg_right h (norm_nonneg B)

end Complex
