module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometric growth against exponential decay in a geometric scale

For `x ≥ 0`, Bernoulli's inequality `L ^ m ≥ 1 + m (L - 1)` compares the terms `a^m e^{-x L^m}` with
a geometric sequence, `a^m e^{-x L^m} ≤ e^{-x} q^m` with `q = a e^{-x (L - 1)}`.  Hence for `q < 1`

`∑_{m ≥ 0} a^m e^{-x L^m} ≤ e^{-x} / (1 - q)`.

In the proof of [WL] `lem:cross-wrapping`(ii) such a series, with `a = 3 L`, sums over the steps `j`
the bounds of the groups made at `j`: in units of the scale `j = k - m` the lengths of the scale `k`
are multiplied by `L^m`, and the number of traversals and the amplitudes grow by at most `(3L)^m`.
For `x ≥ 2` and `L ≥ 3` we have `q ≤ 3 e^{-2} ≤ 1/2`, and the sum is at most `2 e^{-x}`.

## Main statements

* `Real.pow_mul_exp_neg_mul_pow_le`: the comparison of the terms.
* `Real.summable_pow_mul_exp_neg_mul_pow`, `Real.tsum_pow_mul_exp_neg_mul_pow_le`: the series.
* `Real.summable_three_mul_pow_mul_exp_neg_mul_pow`,
  `Real.tsum_three_mul_pow_mul_exp_neg_mul_pow_le`: the series with `a = 3 L` of
  [WL] `lem:cross-wrapping`(ii).

Mathlib candidates, for `Mathlib/Analysis/SpecialFunctions/Exp.lean`, next to
`Real.summable_pow_mul_exp_neg_nat_mul`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:cross-wrapping`(ii).
-/

public section

namespace Real

variable {a x L : ℝ}

/-- `a^m e^{-x L^m} ≤ e^{-x} (a e^{-x (L - 1)})^m` for `a, x ≥ 0` and `L ≥ -1`, by Bernoulli's
inequality. -/
theorem pow_mul_exp_neg_mul_pow_le (ha : 0 ≤ a) (hx : 0 ≤ x) (hL : -1 ≤ L) (m : ℕ) :
    a ^ m * exp (-(x * L ^ m)) ≤ exp (-x) * (a * exp (-(x * (L - 1)))) ^ m := by
  have hB : 1 + m * (L - 1) ≤ L ^ m := by
    simpa using one_add_mul_le_pow (a := L - 1) (by linarith) m
  calc a ^ m * exp (-(x * L ^ m)) ≤ a ^ m * exp (-(x * (1 + m * (L - 1)))) := by gcongr
    _ = exp (-x) * (a * exp (-(x * (L - 1)))) ^ m := by
      rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]
      ring_nf

/-- The series `∑ a^m e^{-x L^m}` converges if `a e^{-x (L - 1)} < 1`. -/
theorem summable_pow_mul_exp_neg_mul_pow (ha : 0 ≤ a) (hx : 0 ≤ x) (hL : -1 ≤ L)
    (hq : a * exp (-(x * (L - 1))) < 1) :
    Summable fun m : ℕ ↦ a ^ m * exp (-(x * L ^ m)) :=
  .of_nonneg_of_le (fun _ ↦ by positivity) (pow_mul_exp_neg_mul_pow_le ha hx hL)
    ((summable_geometric_of_lt_one (by positivity) hq).mul_left _)

/-- **Geometric growth against exponential decay in a geometric scale**:
`∑_{m ≥ 0} a^m e^{-x L^m} ≤ e^{-x} / (1 - a e^{-x (L - 1)})` if `a e^{-x (L - 1)} < 1`. -/
theorem tsum_pow_mul_exp_neg_mul_pow_le (ha : 0 ≤ a) (hx : 0 ≤ x) (hL : -1 ≤ L)
    (hq : a * exp (-(x * (L - 1))) < 1) :
    ∑' m : ℕ, a ^ m * exp (-(x * L ^ m)) ≤ exp (-x) / (1 - a * exp (-(x * (L - 1)))) := by
  have hq0 : 0 ≤ a * exp (-(x * (L - 1))) := by positivity
  refine ((summable_pow_mul_exp_neg_mul_pow ha hx hL hq).tsum_le_tsum
    (pow_mul_exp_neg_mul_pow_le ha hx hL)
    ((summable_geometric_of_lt_one hq0 hq).mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq, div_eq_mul_inv]

/-- The ratio of [WL] `lem:cross-wrapping`(ii): `3 L e^{-x (L - 1)} ≤ 1/2` for `x ≥ 2`, `L ≥ 3`,
from `L ≤ e^{L - 1}` and `6 ≤ e²`. -/
theorem three_mul_mul_exp_neg_le_half (hx : 2 ≤ x) (hL : 3 ≤ L) :
    3 * L * exp (-(x * (L - 1))) ≤ 1 / 2 := by
  have hL1 : L ≤ exp (L - 1) := by linarith [add_one_le_exp (L - 1)]
  have h6 : 6 ≤ exp 2 := by
    have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_gt_d9]
  calc 3 * L * exp (-(x * (L - 1))) ≤ 3 * exp (L - 1) * exp (-(2 * (L - 1))) := by
        gcongr
        linarith
    _ = 3 * exp (-(L - 1)) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring
    _ ≤ 3 * exp (-2) := by
        gcongr
        linarith
    _ ≤ 1 / 2 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos 2) two_pos]
        linarith

/-- The series `∑ (3L)^m e^{-x L^m}` of [WL] `lem:cross-wrapping`(ii) converges. -/
theorem summable_three_mul_pow_mul_exp_neg_mul_pow (hx : 2 ≤ x) (hL : 3 ≤ L) :
    Summable fun m : ℕ ↦ (3 * L) ^ m * exp (-(x * L ^ m)) :=
  summable_pow_mul_exp_neg_mul_pow (by linarith) (by linarith) (by linarith)
    ((three_mul_mul_exp_neg_le_half hx hL).trans_lt one_half_lt_one)

/-- **The sum over the steps in [WL] `lem:cross-wrapping`(ii)**: for `x ≥ 2` and `L ≥ 3`,
`∑_{m ≥ 0} (3L)^m e^{-x L^m} ≤ 2 e^{-x}`. -/
theorem tsum_three_mul_pow_mul_exp_neg_mul_pow_le (hx : 2 ≤ x) (hL : 3 ≤ L) :
    ∑' m : ℕ, (3 * L) ^ m * exp (-(x * L ^ m)) ≤ 2 * exp (-x) := by
  have hq := three_mul_mul_exp_neg_le_half hx hL
  refine (tsum_pow_mul_exp_neg_mul_pow_le (by linarith) (by linarith) (by linarith)
    (hq.trans_lt one_half_lt_one)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [exp_pos (-x)]

end Real
