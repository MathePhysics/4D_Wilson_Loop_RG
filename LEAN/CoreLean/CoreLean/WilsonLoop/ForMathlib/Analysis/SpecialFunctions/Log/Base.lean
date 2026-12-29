module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# An exponent bounded by the logarithm of its power

A bound `b ^ m ≤ c * y ^ v` on a power of `b > 1` is a bound on the exponent `m` by a logarithm of
`y`.

## Main statements

* `Real.natCast_le_logb_add_mul_logb`: `m ≤ log_b c + v log_b y` if `b ^ m ≤ c * y ^ v`.

Mathlib candidate, for `Mathlib/Analysis/SpecialFunctions/Log/Base.lean`.
-/

@[expose] public section

namespace Real

/-- **`m ≤ log_b c + v log_b y` if `b ^ m ≤ c * y ^ v`**, for `b > 1` and `c, y > 0`. -/
theorem natCast_le_logb_add_mul_logb {b c y v : ℝ} {m : ℕ} (hb : 1 < b) (hc : 0 < c) (hy : 0 < y)
    (h : b ^ m ≤ c * y ^ v) : (m : ℝ) ≤ logb b c + v * logb b y := by
  have h := logb_le_logb_of_le hb (pow_pos (one_pos.trans hb) m) h
  rwa [logb_pow, logb_self_eq_one hb, mul_one, logb_mul hc.ne' (rpow_pos_of_pos hy v).ne',
    logb_rpow_eq_mul_logb_of_pos hy] at h

end Real
