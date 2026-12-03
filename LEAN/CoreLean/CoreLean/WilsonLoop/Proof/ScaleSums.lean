import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A summation over the scales

The lengths of a loop grow by the factor `L` from each scale to the next finer one, and the
errors of the corner analysis decay exponentially in these lengths.  This file proves the bound
of [WL] `lem:scale-sums` (Section 2.6) on their sum over the scales:
for `x > 0`, `c > 0`, and a real number `L ≥ 2`,

`∑_{m ≥ 0} x L^m e^{-c x L^m} ≤ x e^{-c x} (1 + 2 / (c x))` and
`∑_{m ≥ 0} e^{-c x L^m} ≤ e^{-c x} (1 + 2 / (c x))`.

## Main results

* `CoreLean.WilsonLoop.summable_scale_mul_exp`, `CoreLean.WilsonLoop.tsum_scale_mul_exp_le`:
  the first bound of [WL] `eq:scale-sums`.
* `CoreLean.WilsonLoop.summable_scale_exp`, `CoreLean.WilsonLoop.tsum_scale_exp_le`:
  the second bound.

## Implementation notes

[WL] compares the term of `m ≥ 1` with `2 ∫_{y_{m-1}}^{y_m} e^{-ct} dt`, where `y_m = x L^m`.
The value of this integral is `(2 / c) (e^{-c y_{m-1}} - e^{-c y_m})`, and the comparison is the
inequality `c d ≤ e^{c d} - 1` at `d = y_m - y_{m-1}`, so that the sum telescopes and no integral
is needed.
-/

namespace CoreLean

namespace WilsonLoop

open Real

variable {x c L : ℝ}

/-- The term of `m ≥ 1` of [WL] `eq:scale-sum-term`: if `y ≤ 2 (y - y')` with `y' ≤ y`, then
`y e^{-c y} ≤ (2 / c) (e^{-c y'} - e^{-c y})`. -/
theorem mul_exp_neg_le_exp_sub_exp {y y' : ℝ} (hc : 0 < c) (hy : y ≤ 2 * (y - y')) :
    y * exp (-(c * y)) ≤ 2 / c * (exp (-(c * y')) - exp (-(c * y))) := by
  have h1 : c * (y - y') + 1 ≤ exp (c * (y - y')) := add_one_le_exp _
  have h2 : exp (-(c * y')) = exp (-(c * y)) * exp (c * (y - y')) := by
    rw [← exp_add]; ring_nf
  have h3 : c * (y - y') * exp (-(c * y)) ≤ exp (-(c * y')) - exp (-(c * y)) := by
    rw [h2]
    nlinarith [exp_pos (-(c * y))]
  calc y * exp (-(c * y)) ≤ 2 * (y - y') * exp (-(c * y)) :=
        mul_le_mul_of_nonneg_right hy (exp_pos _).le
    _ = 2 / c * (c * (y - y') * exp (-(c * y))) := by field_simp
    _ ≤ 2 / c * (exp (-(c * y')) - exp (-(c * y))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The terms of `1 ≤ m ≤ n` of the first sum of [WL] `eq:scale-sums` telescope. -/
theorem sum_range_scale_mul_exp_succ_le (hx : 0 < x) (hc : 0 < c) (hL : 2 ≤ L) (n : ℕ) :
    ∑ m ∈ Finset.range n, x * L ^ (m + 1) * exp (-(c * (x * L ^ (m + 1)))) ≤
      2 / c * (exp (-(c * x)) - exp (-(c * (x * L ^ n)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hL0 : 0 < L := by linarith
    have hpow : 0 < x * L ^ n := by positivity
    have hstep : x * L ^ (n + 1) ≤ 2 * (x * L ^ (n + 1) - x * L ^ n) := by
      rw [pow_succ]
      nlinarith
    have := mul_exp_neg_le_exp_sub_exp hc hstep
    linarith

/-- The partial sums of the first sum of [WL] `eq:scale-sums`. -/
theorem sum_range_scale_mul_exp_le (hx : 0 < x) (hc : 0 < c) (hL : 2 ≤ L) (n : ℕ) :
    ∑ m ∈ Finset.range n, x * L ^ m * exp (-(c * (x * L ^ m))) ≤
      x * exp (-(c * x)) * (1 + 2 / (c * x)) := by
  have hrhs : x * exp (-(c * x)) * (1 + 2 / (c * x)) =
      x * exp (-(c * x)) + 2 / c * exp (-(c * x)) := by
    field_simp
  rw [hrhs]
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ n =>
    rw [Finset.sum_range_succ']
    have h := sum_range_scale_mul_exp_succ_le hx hc hL n
    have hpos : 0 ≤ 2 / c * exp (-(c * (x * L ^ n))) := by positivity
    simp only [pow_zero, mul_one]
    linarith

/-- The first series of [WL] `eq:scale-sums` converges. -/
theorem summable_scale_mul_exp (hx : 0 < x) (hc : 0 < c) (hL : 2 ≤ L) :
    Summable fun m : ℕ ↦ x * L ^ m * exp (-(c * (x * L ^ m))) :=
  summable_of_sum_range_le (fun m ↦ by have : 0 < L := by linarith
                                       positivity)
    (sum_range_scale_mul_exp_le hx hc hL)

/-- The first bound of [WL] `lem:scale-sums`:
`∑_{m ≥ 0} x L^m e^{-c x L^m} ≤ x e^{-c x} (1 + 2 / (c x))`. -/
theorem tsum_scale_mul_exp_le (hx : 0 < x) (hc : 0 < c) (hL : 2 ≤ L) :
    ∑' m : ℕ, x * L ^ m * exp (-(c * (x * L ^ m))) ≤ x * exp (-(c * x)) * (1 + 2 / (c * x)) :=
  Real.tsum_le_of_sum_range_le (fun m ↦ by have : 0 < L := by linarith
                                           positivity)
    (sum_range_scale_mul_exp_le hx hc hL)

/-- Each term of the second sum of [WL] `eq:scale-sums` is at most `x⁻¹` times the term of the
first. -/
theorem scale_exp_le (hx : 0 < x) (hL : 1 ≤ L) (m : ℕ) :
    exp (-(c * (x * L ^ m))) ≤ x⁻¹ * (x * L ^ m * exp (-(c * (x * L ^ m)))) := by
  have h1 : 1 ≤ L ^ m := one_le_pow₀ hL
  have h2 : x⁻¹ * (x * L ^ m * exp (-(c * (x * L ^ m)))) = L ^ m * exp (-(c * (x * L ^ m))) := by
    field_simp
  rw [h2]
  exact le_mul_of_one_le_left (exp_pos _).le h1

/-- The second series of [WL] `eq:scale-sums` converges. -/
theorem summable_scale_exp (hx : 0 < x) (hc : 0 < c) (hL : 2 ≤ L) :
    Summable fun m : ℕ ↦ exp (-(c * (x * L ^ m))) :=
  Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) (scale_exp_le hx (by linarith))
    ((summable_scale_mul_exp hx hc hL).mul_left x⁻¹)

/-- The second bound of [WL] `lem:scale-sums`:
`∑_{m ≥ 0} e^{-c x L^m} ≤ e^{-c x} (1 + 2 / (c x))`. -/
theorem tsum_scale_exp_le (hx : 0 < x) (hc : 0 < c) (hL : 2 ≤ L) :
    ∑' m : ℕ, exp (-(c * (x * L ^ m))) ≤ exp (-(c * x)) * (1 + 2 / (c * x)) := by
  have hsum := summable_scale_mul_exp hx hc hL
  calc ∑' m : ℕ, exp (-(c * (x * L ^ m)))
      ≤ ∑' m : ℕ, x⁻¹ * (x * L ^ m * exp (-(c * (x * L ^ m)))) :=
        (summable_scale_exp hx hc hL).tsum_le_tsum (scale_exp_le hx (by linarith))
          (hsum.mul_left x⁻¹)
    _ = x⁻¹ * ∑' m : ℕ, x * L ^ m * exp (-(c * (x * L ^ m))) := tsum_mul_left
    _ ≤ x⁻¹ * (x * exp (-(c * x)) * (1 + 2 / (c * x))) :=
        mul_le_mul_of_nonneg_left (tsum_scale_mul_exp_le hx hc hL) (by positivity)
    _ = exp (-(c * x)) * (1 + 2 / (c * x)) := by field_simp

end WilsonLoop

end CoreLean
