module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Real powers: bounds on an interval, and powers of square roots

On an interval `[a, b]` with `0 < a`, the power `x ↦ x ^ t` is monotone for `t ≥ 0` and antitone
for `t ≤ 0`, so that it is at most `max (a ^ t) (b ^ t)` there, whatever the sign of `t`.  The
powers of a square root are real powers: `√x ^ n = x ^ (n / 2)`.

## Main statements

* `Real.rpow_le_max_of_mem_Icc`: `x ^ t ≤ max (a ^ t) (b ^ t)` for `x ∈ [a, b]`, `0 < a`.
* `Real.sqrt_pow_eq_rpow`: `√x ^ n = x ^ (n / 2)` for `x ≥ 0`.
-/

namespace Real

/-- **A real power on an interval `[a, b]`, `0 < a`, is at most its larger value at the ends**,
whatever the sign of the exponent. -/
theorem rpow_le_max_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a b) (t : ℝ) :
    x ^ t ≤ max (a ^ t) (b ^ t) := by
  rcases le_total 0 t with ht | ht
  · exact (rpow_le_rpow (ha.le.trans hx.1) hx.2 ht).trans (le_max_right _ _)
  · exact (rpow_le_rpow_of_nonpos ha hx.1 ht).trans (le_max_left _ _)

/-- `√x ^ n = x ^ (n / 2)` for `x ≥ 0`; for instance `|p|³ = (|p|²)^{3/2}`. -/
theorem sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √x ^ n = x ^ ((n : ℝ) / 2) := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx, one_div_mul_eq_div]

end Real
