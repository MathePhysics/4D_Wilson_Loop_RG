module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith

/-!
# A bound of the shifted geometric sums

`(x - 1) Σ_{i < n} x^{i+1} = x^{n+1} - x ≤ x^{n+1}` for `x ≥ 0`, and its consequence
`8 Σ_{i < n} x^{i+1} ≤ 9 x^n` for `x ≥ 9`: the sum of the powers of `x ≥ 9` up to `x^n` is at most
`9/8` times the last one.

## Main statements

* `mul_sum_range_pow_succ_le`: `(x - 1) Σ_{i < n} x^{i+1} ≤ x^{n+1}` for `0 ≤ x`.
* `eight_mul_sum_range_pow_succ_le`: `8 Σ_{i < n} x^{i+1} ≤ 9 x^n` for `9 ≤ x`.
-/

@[expose] public section

open Finset

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **The shifted geometric sum**: `(x - 1) Σ_{i < n} x^{i+1} ≤ x^{n+1}` for `0 ≤ x`; the
difference is `x` (`geom_sum_mul`). -/
theorem mul_sum_range_pow_succ_le {x : R} (hx : 0 ≤ x) (n : ℕ) :
    (x - 1) * ∑ i ∈ range n, x ^ (i + 1) ≤ x ^ (n + 1) := by
  have h : (x - 1) * ∑ i ∈ range n, x ^ (i + 1) = x ^ (n + 1) - x := by
    simp_rw [pow_succ', ← mul_sum]
    rw [mul_left_comm, mul_comm (x - 1), geom_sum_mul, mul_sub, mul_one]
  rw [h]
  linarith

/-- **The powers of `x ≥ 9` sum to at most `9/8` of the last**:
`8 Σ_{i < n} x^{i+1} ≤ 9 x^n`. -/
theorem eight_mul_sum_range_pow_succ_le {x : R} (hx : 9 ≤ x) (n : ℕ) :
    8 * ∑ i ∈ range n, x ^ (i + 1) ≤ 9 * x ^ n := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hs : 0 ≤ ∑ i ∈ range n, x ^ (i + 1) := sum_nonneg fun _ _ ↦ pow_nonneg hx0 _
  have h := mul_sum_range_pow_succ_le hx0 n
  have hxn : 0 ≤ x ^ n := pow_nonneg hx0 n
  rw [pow_succ] at h
  -- `8 x Σ ≤ 9 (x - 1) Σ ≤ 9 x^{n+1}`, then divide by `x > 0`
  have h1 : x * (8 * ∑ i ∈ range n, x ^ (i + 1)) ≤ x * (9 * x ^ n) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx) hs]
  exact le_of_mul_le_mul_left h1 (lt_of_lt_of_le (by norm_num) hx)
