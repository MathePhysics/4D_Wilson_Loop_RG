module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# `1 + log` of a product

`1 + log x ≤ (1 + log a) (1 + log b)` for `0 < x ≤ a b` with `a, b ≥ 1`. It separates the factors
of an upper bound inside a logarithm, for instance a cutoff `K + 2 ≤ 3 K` from a constant.

## Main statements

* `Real.one_add_log_le_mul`: the bound above.
-/

public section

namespace Real

/-- Separate the two factors of an upper bound inside the logarithm:
`1 + log x ≤ (1 + log a) (1 + log b)` for `0 < x ≤ a b` and `a, b ≥ 1`. -/
theorem one_add_log_le_mul {x a b : ℝ} (hx : 0 < x) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : x ≤ a * b) : 1 + log x ≤ (1 + log a) * (1 + log b) := by
  have hlog := log_le_log hx h
  rw [log_mul (by positivity) (by positivity)] at hlog
  linarith only [hlog, mul_nonneg (log_nonneg ha) (log_nonneg hb)]

end Real
