module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithm of the norm near `0`

Near `0` in a normed space, `|log ‖x‖| ≤ ‖x‖⁻¹` (`Real.isBigO_log_norm_nhds_zero`, from
`|t log t| < 1` on `(0, 1]`, `Real.abs_log_mul_self_lt`), so that a logarithm costs at most one
power of the norm: if `f = O(‖x‖^{k+1})`, then `log ‖x‖ • f(x) = O(‖x‖^k)`
(`Real.isBigO_log_norm_smul_nhds_zero`), and the same with `log (1/‖x‖)`
(`Real.isBigO_log_one_div_norm_smul_nhds_zero`).  This is how the logarithms of the infrared
expansions of the one-loop bubbles (Supplement `S-lem:infrared`) are absorbed into their error
terms.

## Main statements

* `Real.isBigO_log_norm_nhds_zero`: `log ‖x‖ = O(‖x‖⁻¹)` at `0`.
* `Real.isBigO_log_norm_smul_nhds_zero`, `Real.isBigO_log_one_div_norm_smul_nhds_zero`:
  `f = O(‖x‖^{k+1})` implies `log ‖x‖ • f(x) = O(‖x‖^k)` and `log (1/‖x‖) • f(x) = O(‖x‖^k)`.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Real

variable {E V : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`log ‖x‖ = O(‖x‖⁻¹)` at `0`**: `|log ‖x‖| ≤ ‖x‖⁻¹` for `‖x‖ ≤ 1`, from
`|t log t| < 1` on `(0, 1]` (`Real.abs_log_mul_self_lt`); both sides are `0` at `‖x‖ = 0`. -/
theorem isBigO_log_norm_nhds_zero : (fun x : E ↦ log ‖x‖) =O[𝓝 0] fun x ↦ ‖x‖⁻¹ := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) one_pos] with x hx
  rw [mem_closedBall_zero_iff] at hx
  rw [one_mul, norm_inv, norm_norm, norm_eq_abs]
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h, log_zero, abs_zero, inv_zero]
  · have hl := abs_log_mul_self_lt ‖x‖ h hx
    rw [abs_mul, abs_of_pos h] at hl
    rw [inv_eq_one_div, le_div_iff₀ h]
    exact hl.le

/-- **A logarithm costs at most one power of the norm**: if `f(x) = O(‖x‖^{k+1})` at `0`, then
`log ‖x‖ • f(x) = O(‖x‖^k)` (`isBigO_log_norm_nhds_zero`). -/
theorem isBigO_log_norm_smul_nhds_zero {f : E → V} {k : ℕ}
    (hf : f =O[𝓝 0] fun x ↦ ‖x‖ ^ (k + 1)) :
    (fun x ↦ log ‖x‖ • f x) =O[𝓝 0] fun x ↦ ‖x‖ ^ k := by
  refine (isBigO_log_norm_nhds_zero.smul hf).trans
    (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_))
  rw [one_mul, smul_eq_mul]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · rw [pow_succ', inv_mul_cancel_left₀ h]

/-- **A logarithm costs at most one power of the norm**: if `f(x) = O(‖x‖^{k+1})` at `0`, then
`log (1/‖x‖) • f(x) = O(‖x‖^k)` (`isBigO_log_norm_smul_nhds_zero`). -/
theorem isBigO_log_one_div_norm_smul_nhds_zero {f : E → V} {k : ℕ}
    (hf : f =O[𝓝 0] fun x ↦ ‖x‖ ^ (k + 1)) :
    (fun x ↦ log (1 / ‖x‖) • f x) =O[𝓝 0] fun x ↦ ‖x‖ ^ k := by
  simpa only [one_div, log_inv, neg_smul] using (isBigO_log_norm_smul_nhds_zero hf).neg_left

end Real
