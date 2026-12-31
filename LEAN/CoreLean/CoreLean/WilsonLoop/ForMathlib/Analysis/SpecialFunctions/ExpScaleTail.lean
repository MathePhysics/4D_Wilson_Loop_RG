module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial

/-!
# The tail of a series with exponential decay in a geometric scale

For `q > 1`, `c > 0` and every power `p`, the terms `(q ^ h) ^ p e^{-c q^h}` decay in `h` whatever
the size of `c`.  Half of the rate absorbs the power `p + 1` and leaves a factor `q ^ (-h)`; the
other half keeps the size `e^{-T/2}` of the first term of the tail, where `T ≤ c q^m`:

`∑_{i ≥ 0} (q ^ (m + i)) ^ p e^{-c q^(m + i)} ≤ C e^{-T/2}`, with `C` depending only on `q, c, p`.

`Real.tsum_pow_mul_exp_neg_mul_pow_le` has a sharper constant, but needs `c` large enough for its
ratio to be less than `1`.

## Main statements

* `Real.exists_pow_pow_mul_exp_neg_le`: the comparison of the terms with a geometric sequence.
* `Real.summable_pow_pow_mul_exp_neg`: the series converges.
* `Real.exists_tsum_pow_pow_mul_exp_neg_le`: the bound of the tail.

Mathlib candidates, for `Mathlib/Analysis/SpecialFunctions/Exp.lean`.
-/

public section

namespace Real

variable {q c : ℝ}

/-- The terms of the tail beyond `m` are at most a geometric sequence of ratio `q⁻¹`, times
`e^{-T/2}` for every lower bound `T` of the first exponent `c q^m`. -/
theorem exists_pow_pow_mul_exp_neg_le (hq : 1 ≤ q) (hc : 0 < c) (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (T : ℝ) (m : ℕ), T ≤ c * q ^ m → ∀ i : ℕ,
      (q ^ (m + i)) ^ p * exp (-(c * q ^ (m + i))) ≤ A * exp (-(T / 2)) * q⁻¹ ^ i := by
  refine ⟨(p + 1).factorial / (c / 2) ^ (p + 1) * exp (c / 2), by positivity, fun T m hT i ↦ ?_⟩
  set A := (p + 1).factorial / (c / 2) ^ (p + 1) * exp (c / 2)
  have hq0 : 0 < q := one_pos.trans_le hq
  have hx : q ^ i ≤ q ^ (m + i) := pow_le_pow_right₀ hq (Nat.le_add_left i m)
  have hT' : T / 2 ≤ c / 2 * q ^ (m + i) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (Nat.le_add_right m i)) hc.le
    linarith
  have h := pow_add_mul_exp_neg_le 0 (p + 1) (half_pos hc) (add_halves c).le
    (by positivity : 0 ≤ q ^ (m + i))
  rw [zero_add, pow_zero, one_mul] at h
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (q ^ (m + i)) ^ p * exp (-(c * q ^ (m + i))) * q ^ i
      ≤ (q ^ (m + i)) ^ p * exp (-(c * q ^ (m + i))) * q ^ (m + i) := by gcongr
    _ = (q ^ (m + i)) ^ (p + 1) * exp (-(c * q ^ (m + i))) := by ring
    _ ≤ A * exp (-(c / 2 * q ^ (m + i))) := h
    _ ≤ A * exp (-(T / 2)) := by gcongr

/-- The series `∑ (q ^ h) ^ p e^{-c q^h}` over `h ≥ m` converges for all `q > 1` and `c > 0`. -/
theorem summable_pow_pow_mul_exp_neg (hq : 1 < q) (hc : 0 < c) (p m : ℕ) :
    Summable fun i : ℕ ↦ (q ^ (m + i)) ^ p * exp (-(c * q ^ (m + i))) := by
  obtain ⟨A, -, hA⟩ := exists_pow_pow_mul_exp_neg_le hq.le hc p
  exact .of_nonneg_of_le (fun _ ↦ by positivity) (hA _ m le_rfl)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)).mul_left _)

/-- **The tail of a series with exponential decay in a geometric scale**: for `q > 1` and `c > 0`
there is `C` with `∑_{h ≥ m} (q ^ h) ^ p e^{-c q^h} ≤ C e^{-T/2}` whenever `T ≤ c q^m`. -/
theorem exists_tsum_pow_pow_mul_exp_neg_le (hq : 1 < q) (hc : 0 < c) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (m : ℕ), T ≤ c * q ^ m →
      ∑' i : ℕ, (q ^ (m + i)) ^ p * exp (-(c * q ^ (m + i))) ≤ C * exp (-(T / 2)) := by
  obtain ⟨A, hA0, hA⟩ := exists_pow_pow_mul_exp_neg_le hq.le hc p
  have hr : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hr0 : 0 ≤ q⁻¹ := by positivity
  refine ⟨A * (1 - q⁻¹)⁻¹, mul_pos hA0 (inv_pos.2 (sub_pos.2 hr)), fun T m hT ↦ ?_⟩
  refine ((summable_pow_pow_mul_exp_neg hq hc p m).tsum_le_tsum (hA T m hT)
    ((summable_geometric_of_lt_one hr0 hr).mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr, mul_right_comm]

end Real
