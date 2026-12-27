module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The exponential series without its constant term

`Σ_{n ≥ 1} xⁿ / n! = eˣ - 1 ≤ x eˣ`, the bound of the occurrences of a cluster in the expansion of
the exponential of a cluster expansion ([WL] `prop:rooted-sums`(iii): `Σ_{n ≥ 1} |φ|ⁿ / n! ≤ e |φ|`
for `|φ| ≤ 1`).

## Main statements

* `Real.exp_sub_one_le_mul_exp`: `eˣ - 1 ≤ x eˣ` for every real `x`.
* `Real.hasSum_pow_succ_div_factorial`: `Σ_{n ≥ 0} xⁿ⁺¹ / (n + 1)! = eˣ - 1`.
* `ENNReal.tsum_indicator_pow_div_factorial_le`: `Σ_{n ≥ 1} xⁿ / n! ≤ x eˣ` in `ℝ≥0∞`, for `x ≥ 0`.

Mathlib candidates, for `Mathlib/Analysis/SpecialFunctions/Exponential.lean`.
-/

@[expose] public section

open scoped Nat

namespace Real

/-- **`eˣ - 1 ≤ x eˣ`** for every real `x`: it is `1 - x ≤ e^{-x}` multiplied by `eˣ`. -/
theorem exp_sub_one_le_mul_exp (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [exp_neg, inv_mul_cancel₀ (exp_pos x).ne'] at h
  linarith

/-- **The exponential series without its constant term**: `Σ_{n ≥ 0} xⁿ⁺¹ / (n + 1)! = eˣ - 1`. -/
theorem hasSum_pow_succ_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / (n + 1)!) (exp x - 1) := by
  have h : HasSum (fun n : ℕ ↦ x ^ n / n !) (exp x) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  simpa using (hasSum_nat_add_iff' 1).2 h

end Real

/-- **The exponential series without its constant term is at most `x eˣ`**:
`Σ_{n ≥ 1} xⁿ / n! = eˣ - 1 ≤ x eˣ` for `x ≥ 0`, in `ℝ≥0∞`. -/
theorem ENNReal.tsum_indicator_pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) :
    ∑' n : ℕ, {n : ℕ | 1 ≤ n}.indicator (fun n ↦ ENNReal.ofReal (x ^ n / n !)) n ≤
      ENNReal.ofReal (x * Real.exp x) := by
  have hs := Real.hasSum_pow_succ_div_factorial x
  rw [tsum_eq_zero_add' CompleteLattice.summable, Set.indicator_of_notMem (by simp), zero_add,
    tsum_congr fun n ↦ Set.indicator_of_mem (Nat.le_add_left 1 n) _,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable, hs.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (Real.exp_sub_one_le_mul_exp x)
