module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The exponential minus one

`exp (K s) - 1` is at most a given `r > 0` for all `s` below a positive number, which depends on
`K` and `r` only; and a factor `R ≥ 1` in the exponent gains a factor `R⁻¹` in the bound of
`e^z - 1`.

## Main statements

* `Real.exists_pos_forall_exp_mul_sub_one_le`: for `K ≥ 0` and `r > 0` there is `c > 0` with
  `exp (K s) - 1 ≤ r` for every `s ≤ c`.
* `Real.mul_exp_sub_one_le`: `R (e^x - 1) ≤ e^{R x} - 1` for `R ≥ 1` (Bernoulli's inequality).
* `Complex.norm_exp_sub_one_le_exp_mul_div`: **`|e^z - 1| ≤ e^{R|z|}/R`** for `R ≥ 1`, the bound of
  a Mayer factor of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:activity-term`, the
  proof, step D).
-/

@[expose] public section

namespace Real

/-- For `K ≥ 0` and `r > 0` there is `c > 0` such that `exp (K s) - 1 ≤ r` for every `s ≤ c`. -/
theorem exists_pos_forall_exp_mul_sub_one_le {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∃ c > 0, ∀ s ≤ c, exp (K * s) - 1 ≤ r := by
  have hlog : 0 < log (1 + r) := log_pos (by linarith)
  refine ⟨log (1 + r) / (K + 1), by positivity, fun s hs ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)] at hs
  rw [sub_le_iff_le_add', ← le_log_iff_exp_le (by linarith)]
  rcases le_total s 0 with h | h <;> nlinarith

/-- `R (e^x - 1) ≤ e^{R x} - 1` for `R ≥ 1` and every real `x`: Bernoulli's inequality for
`e^x = 1 + (e^x - 1)`. -/
theorem mul_exp_sub_one_le {R : ℝ} (hR : 1 ≤ R) (x : ℝ) : R * (exp x - 1) ≤ exp (R * x) - 1 := by
  have h := one_add_mul_self_le_rpow_one_add (s := exp x - 1) (by linarith [exp_pos x]) hR
  rw [add_sub_cancel, ← exp_mul, mul_comm x] at h
  linarith

end Real

/-- **`|e^z - 1| ≤ e^{R|z|}/R`** for `R ≥ 1`.  In the Core's `lem:activity-term` (the proof, step D)
Cauchy's estimate on the circle of radius `R` in the parameter of `e^{τz}` gives a bound of this
form with a constant `4`. -/
theorem Complex.norm_exp_sub_one_le_exp_mul_div {R : ℝ} (hR : 1 ≤ R) (z : ℂ) :
    ‖exp z - 1‖ ≤ Real.exp (R * ‖z‖) / R := by
  have h1 : ‖exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
    simpa using norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  rw [le_div_iff₀ (by linarith)]
  nlinarith [Real.mul_exp_sub_one_le hR ‖z‖]
