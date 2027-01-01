module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite sums of the binomial geometric series over lags

`Finset.sum_choose_mul_pow_sub_le`: for `0 ≤ x < 1` and a finite set of indices `j ≤ n`, the sum of
`(n - j + k).choose k * x ^ (n - j)` is at most `1 / (1 - x) ^ (k + 1)`, the sum of the whole series
(`tsum_choose_mul_geometric_of_norm_lt_one`). The case `k = 0` is
`Finset.sum_pow_sub_le_inv_one_sub`; polynomial weights in the lag reduce to it.

A Mathlib candidate, for `Mathlib/Analysis/SpecificLimits/Normed.lean`.
-/

public section

namespace Finset

/-- The binomial geometric sum over the lags `n - j` of a finite set of indices `j ≤ n` is at most
the sum of the series, `1 / (1 - x) ^ (k + 1)`, for `0 ≤ x < 1`. -/
theorem sum_choose_mul_pow_sub_le {s : Finset ℕ} {n : ℕ} {x : ℝ} (k : ℕ) (hs : ∀ j ∈ s, j ≤ n)
    (hx : 0 ≤ x) (hx₁ : x < 1) :
    ∑ j ∈ s, ((n - j + k).choose k : ℝ) * x ^ (n - j) ≤ 1 / (1 - x) ^ (k + 1) := by
  have hinj : Set.InjOn (fun j ↦ n - j) (s : Set ℕ) := fun i hi j hj hij ↦ by
    have := hs i hi
    have := hs j hj
    simp only at hij
    omega
  rw [← sum_image (f := fun m ↦ ((m + k).choose k : ℝ) * x ^ m) hinj]
  exact sum_le_hasSum _ (fun m _ ↦ by positivity)
    (hasSum_choose_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hx]))

end Finset
