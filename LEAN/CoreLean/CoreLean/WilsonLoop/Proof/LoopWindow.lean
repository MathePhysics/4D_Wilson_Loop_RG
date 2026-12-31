module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpScaleTail

/-!
# The logarithmic window of the loop comparison — Supplement `eq:loop-windows`

At the stopping step the comparison of two runs splits the orders at the window

`m = min {n ≥ 1 | c L^{n/2} ≥ 4 log (K + 2)}`.

The cross and wrapping groups and the constant part of the exponent made at the recent ages
`n ≤ m` are compared, at a cost bounded by their number of traversals; at the older ages they are
estimated separately, by the exponential decay in the length `L^{n/2}`.  This file proves the
numerical statements about one and the same window, for every `L > 1` and every rate `c > 0`: it
exists, `L^{2m}` and the traversals of the recent ages are at most `C (1 + log K)^4`, and the older
ages sum to at most `C (K + 2)^{-2}`.  These are the two terms of `eq:loop-numbers` which do not
involve the length `H`.

## Main statements

* `exists_isLeast_window`: a window exists for every threshold.
* `pow_le_of_isLeast_window`: minimality bounds the scale at the window by the threshold.
* `sum_range_pow_succ_le`: the traversals of the recent ages, by the last scale.
* `exists_loopWindow_bounds`: Supplement `eq:loop-windows` with its two consequences.

## Implementation notes

The power `L^{n/2}` is written `√L ^ n` (`Real.sqrt_pow_eq_rpow`).  The rate `c` is the constant
`c_×` of the source after its decrease by a fixed factor.  At age `i` the number of traversals is
`L^{i+1}` times the one at the stopping step, since the groups made at the order `j` traverse the
loop of the order `j - 1`.  Both sums contain the age `m`, so a caller may count it on either side.

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `eq:loop-windows`,
`eq:loop-numbers` and `prop:dressed-loops-two-runs`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-- The window of Supplement `eq:loop-windows` exists, for every threshold `T`: some least `n ≥ 1`
has `T ≤ c q^n`. -/
theorem exists_isLeast_window {q c : ℝ} (hq : 1 < q) (hc : 0 < c) (T : ℝ) :
    ∃ m : ℕ, IsLeast {n : ℕ | 1 ≤ n ∧ T ≤ c * q ^ n} m := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / c) hq
  have hne : {n : ℕ | 1 ≤ n ∧ T ≤ c * q ^ n}.Nonempty := by
    refine ⟨n + 1, n.succ_pos, ?_⟩
    rw [← div_le_iff₀' hc]
    exact hn.le.trans (pow_le_pow_right₀ hq.le n.le_succ)
  exact ⟨_, Nat.sInf_mem hne, fun _ h ↦ Nat.sInf_le h⟩

/-- Minimality of the window of Supplement `eq:loop-windows`: its scale exceeds the threshold by
at most one factor `q`, unless the window is `1`. -/
theorem pow_le_of_isLeast_window {q c T : ℝ} {m : ℕ} (hq : 0 ≤ q) (hc : 0 < c)
    (hm : IsLeast {n : ℕ | 1 ≤ n ∧ T ≤ c * q ^ n} m) : q ^ m ≤ q * max 1 (T / c) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm.1.1
  rw [pow_succ']
  refine mul_le_mul_of_nonneg_left ?_ hq
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · refine le_max_of_le_right ((le_div_iff₀' hc).2 (le_of_not_ge fun h ↦ ?_))
    exact n.not_succ_le_self (hm.2 ⟨hn, h⟩)

/-- The numbers of traversals `L^{i+1}` of the ages `i ≤ m` sum to at most `L^2 / (L - 1)` times
the last scale `L^m`. -/
theorem sum_range_pow_succ_le {L : ℝ} (hL : 1 < L) (m : ℕ) :
    ∑ i ∈ range (m + 1), L ^ (i + 1) ≤ L ^ 2 / (L - 1) * L ^ m := by
  have hL1 : 0 < L - 1 := sub_pos.2 hL
  simp_rw [pow_succ]
  rw [← sum_mul, geom_sum_eq hL.ne', div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hL1.le
  linear_combination zero_lt_one.trans hL

/-- `log (K + 2) ≤ 2 (1 + log K)` for `K ≥ 1`. -/
private theorem log_add_two_le {K : ℕ} (hK : 1 ≤ K) :
    Real.log ((K : ℝ) + 2) ≤ 2 * (1 + Real.log K) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos three_pos
  calc Real.log ((K : ℝ) + 2) ≤ Real.log (3 * K) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 3 + Real.log K := Real.log_mul three_ne_zero (by positivity)
    _ ≤ 2 * (1 + Real.log K) := by linarith [Real.log_nonneg hK']

/-- **The logarithmic window** (Supplement `eq:loop-windows` and the paragraph after it).  For
`L > 1` and a rate `c > 0` there is a constant `C`, such that for every cutoff `K ≥ 1` the least
`m ≥ 1` with `c L^{m/2} ≥ 4 log (K + 2)` exists and

* `L^{2m} ≤ C (1 + log K)^4`;
* the numbers of traversals `L^{i+1}` of the recent ages `i ≤ m` sum to at most `C (1 + log K)^4`;
* the bounds `L^h e^{-c L^{h/2}}` of the older ages `h ≥ m` are summable, with sum at most
  `C (K + 2)^{-2}`. -/
theorem exists_loopWindow_bounds (L c : ℝ) (hL : 1 < L) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K → ∃ m : ℕ,
      IsLeast {n : ℕ | 1 ≤ n ∧ 4 * Real.log ((K : ℝ) + 2) ≤ c * √L ^ n} m ∧
      L ^ (2 * m) ≤ C * (1 + Real.log K) ^ 4 ∧
      (∑ i ∈ range (m + 1), L ^ (i + 1)) ≤ C * (1 + Real.log K) ^ 4 ∧
      (Summable fun i : ℕ ↦ L ^ (m + i) * Real.exp (-(c * √L ^ (m + i)))) ∧
      (∑' i : ℕ, L ^ (m + i) * Real.exp (-(c * √L ^ (m + i)))) ≤ C / ((K : ℝ) + 2) ^ 2 := by
  have hq : 1 < √L := Real.lt_sqrt_of_sq_lt (by simpa using hL)
  have hL0 : 0 < L := one_pos.trans hL
  have hL1 : 0 < L - 1 := sub_pos.2 hL
  have hLq (n : ℕ) : L ^ n = (√L ^ n) ^ 2 := by rw [pow_right_comm, Real.sq_sqrt hL0.le]
  obtain ⟨A, hA, htail⟩ := Real.exists_tsum_pow_pow_mul_exp_neg_le hq hc 2
  set B : ℝ := (√L * max 1 (8 / c)) ^ 4
  set D : ℝ := L ^ 2 / (L - 1)
  have hB : 0 < B := by positivity
  have hD : 0 < D := by positivity
  refine ⟨B + D * B + A, by positivity, fun K hK ↦ ?_⟩
  have hlog : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  obtain ⟨m, hm⟩ := exists_isLeast_window hq hc (4 * Real.log ((K : ℝ) + 2))
  -- the scale at the window
  have hscale : √L ^ m ≤ √L * max 1 (8 / c) * (1 + Real.log K) := by
    refine (pow_le_of_isLeast_window (by positivity) hc hm).trans ?_
    rw [mul_assoc]
    gcongr
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by linarith)) ?_
    calc 4 * Real.log ((K : ℝ) + 2) / c ≤ 8 / c * (1 + Real.log K) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith [log_add_two_le hK]) hc.le
      _ ≤ max 1 (8 / c) * (1 + Real.log K) := by gcongr; exact le_max_right _ _
  have hvol : L ^ (2 * m) ≤ B * (1 + Real.log K) ^ 4 := by
    calc L ^ (2 * m) = (√L ^ m) ^ 4 := by rw [mul_comm, pow_mul, hLq, ← pow_mul]
      _ ≤ (√L * max 1 (8 / c) * (1 + Real.log K)) ^ 4 := by gcongr
      _ = B * (1 + Real.log K) ^ 4 := mul_pow _ _ _
  have hexp : Real.exp (-(4 * Real.log ((K : ℝ) + 2) / 2)) = (((K : ℝ) + 2) ^ 2)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_log (by positivity : (0 : ℝ) < (K + 2) ^ 2), Real.log_pow]
    push_cast
    ring_nf
  refine ⟨m, hm, hvol.trans ?_, (sum_range_pow_succ_le hL m).trans ?_, ?_, ?_⟩
  · gcongr
    linarith [mul_pos hD hB]
  · calc D * L ^ m ≤ D * (B * (1 + Real.log K) ^ 4) := by
          gcongr
          exact (pow_le_pow_right₀ hL.le (by omega)).trans hvol
      _ = D * B * (1 + Real.log K) ^ 4 := (mul_assoc _ _ _).symm
      _ ≤ _ := by gcongr; linarith
  · simpa only [hLq] using Real.summable_pow_pow_mul_exp_neg hq hc 2 m
  · simp only [hLq]
    refine (htail _ m hm.1.2).trans ?_
    rw [hexp, ← div_eq_mul_inv]
    gcongr
    linarith [mul_pos hD hB]

end CoreLean.WilsonLoop
