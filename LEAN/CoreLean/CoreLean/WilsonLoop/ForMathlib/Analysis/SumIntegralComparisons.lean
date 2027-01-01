module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite sums of negative powers by integral comparison

## Main statement

`Finset.sum_Icc_rpow_neg_le` bounds the sum of `i^(-b)` from `H ≥ 1` to any `K` for `b > 1`,
with a constant independent of `K`.

## Implementation notes

On a nonempty interval, keep the first term and compare the remaining sum with the
integral of the decreasing power from `H` to `K`.

## References

Supplement `lem:young-constants` and `prop:two-run-stopping`.
-/

public section

open Finset

/-- The power tail used in Supplement `lem:young-constants` and `prop:two-run-stopping`,
with an explicit constant valid also for the empty interval. -/
theorem Finset.sum_Icc_rpow_neg_le {H K : ℕ} (hH : 1 ≤ H) {b : ℝ} (hb : 1 < b) :
    ∑ i ∈ Icc H K, (i : ℝ) ^ (-b) ≤ (1 + (b - 1)⁻¹) * (H : ℝ) ^ (1 - b) := by
  rcases lt_or_ge K H with hKH | hHK
  · rw [Icc_eq_empty_of_lt hKH, sum_empty]
    positivity
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH₀ := zero_lt_one.trans_le hH₁
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-b)) (Set.Icc (H : ℝ) K) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hH₀.trans_le hx.1) hxy (by linarith)
  rw [← Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (Nat.lt_add_one_of_le hHK),
    ← sum_Ico_add' (fun i : ℕ ↦ (i : ℝ) ^ (-b)) H K 1, add_mul, one_mul]
  refine add_le_add (Real.rpow_le_rpow_of_exponent_le hH₁ (by linarith))
    ((hanti.sum_le_integral_Ico hHK).trans ?_)
  have hzero : (0 : ℝ) ∉ Set.uIcc (H : ℝ) K := by
    rw [Set.uIcc_of_le (by exact_mod_cast hHK)]
    exact fun hx ↦ hH₀.not_ge hx.1
  rw [integral_rpow (.inr ⟨(neg_lt_neg hb).ne, hzero⟩), neg_add_eq_sub, ← neg_div_neg_eq,
    neg_sub, neg_sub, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sub_nonneg.mpr hb.le)
