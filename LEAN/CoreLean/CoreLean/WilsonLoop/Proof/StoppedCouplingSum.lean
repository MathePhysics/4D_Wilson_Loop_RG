module

public import CoreLean.WilsonLoop.Proof.ComparisonWeights
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Coupling powers through the stopping order — Supplement `eq:stopped-density`

For the reference couplings of a tube, `ParameterConstants.TubeSetting.isCouplingSlope_ref`
gives a lower slope of the inverse squares in the distance from the last common order `K`.
We sum up to any order `l` at distance at least `H ≥ 1`, including `l = K - H` of
`def:close-densities`.

## Main statements

* `IsCouplingSlope.sum_rpow_le_of_gap` bounds the sum of powers `2b` by a constant times
  `H^(1 - b)`. In particular `b = a_* + 1` gives the operation tail `H^(-a_*)` in the
  boundary calculation of `lem:young-constants`.
* `IsCouplingSlope.sum_stopped_powers_le` bounds the sum of the two powers per determining
  point in `prop:two-run-stopping`. At `H = S.intervalLength K` the resulting power of `H`
  is summable in `K` by `ComparisonScales.summable_intervalLength_rpow`.

## Implementation notes

Reflect the orders about `K`, separate the term at distance `H` and compare the remaining
sum with the integral of a decreasing power. The centred estimates and the count of
determining points in the density comparison are separate.

## References

Supplement `def:close-densities`, `lem:young-constants`, `prop:two-run-stopping`,
`eq:stopped-density` and [WL] `eq:lf-comparison`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop.IsCouplingSlope

open Finset

variable {G : ℕ → ℝ} {K l H : ℕ} {c gbar : ℝ}

/-- The finite power sum in the proof of Supplement `prop:two-run-stopping`, including
the term at the lower endpoint. -/
private theorem sum_Icc_rpow_neg_le (hH : 1 ≤ H) (hHK : H ≤ K) {b : ℝ} (hb : 1 < b) :
    ∑ i ∈ Icc H K, (i : ℝ) ^ (-b) ≤ (1 + (b - 1)⁻¹) * (H : ℝ) ^ (1 - b) := by
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH₀ := zero_lt_one.trans_le hH₁
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-b)) (Set.Icc (H : ℝ) K) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hH₀.trans_le hx.1) hxy (by linarith)
  rw [← Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (by omega : H < K + 1),
    ← sum_Ico_add' (fun i : ℕ ↦ (i : ℝ) ^ (-b)) H K 1, add_mul, one_mul]
  refine add_le_add (Real.rpow_le_rpow_of_exponent_le hH₁ (by linarith))
    ((hanti.sum_le_integral_Ico hHK).trans ?_)
  have hzero : (0 : ℝ) ∉ Set.uIcc (H : ℝ) K := by
    rw [Set.uIcc_of_le (by exact_mod_cast hHK)]
    exact fun hx ↦ hH₀.not_ge hx.1
  rw [integral_rpow (.inr ⟨by linarith, hzero⟩), neg_add_eq_sub, ← neg_div_neg_eq,
    neg_sub, neg_sub, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sub_nonneg.mpr hb.le)

/-- The slope estimate for the orders at distance at least `H` from `K` in Supplement
`lem:young-constants` and `prop:two-run-stopping`. With `b = a_* + 1` it bounds the sum of
the operation terms below `b₀` by a constant times `H^(-a_*)`. -/
theorem sum_rpow_le_of_gap (h : IsCouplingSlope G K c gbar)
    (hH : 1 ≤ H) (hl : l + H ≤ K) {b : ℝ} (hb : 1 < b) :
    ∑ j ∈ range (l + 1), G j ^ (2 * b) ≤
      c⁻¹ ^ b * (1 + (b - 1)⁻¹) * (H : ℝ) ^ (1 - b) := by
  have hc := h.slope_pos
  have hterm (j : ℕ) (hj : j ∈ range (l + 1)) :
      G j ^ (2 * b) ≤ c⁻¹ ^ b * ((K - j : ℕ) : ℝ) ^ (-b) := by
    have hjl := mem_range.mp hj
    have hjK : j ≤ K := by omega
    have hd : 0 < K - j := by omega
    have hsq : G j ^ 2 ≤ c⁻¹ * ((K - j : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, ← one_div, le_div_iff₀ (by positivity), Nat.cast_sub hjK]
      exact h.sq_mul_le_one hjK
    rw [Real.rpow_mul (h.pos j hjK).le, Real.rpow_two, Real.rpow_neg (Nat.cast_nonneg _),
      ← Real.inv_rpow (Nat.cast_nonneg _), ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (sq_nonneg _) hsq (by linarith)
  calc
    _ ≤ ∑ j ∈ range (l + 1), c⁻¹ ^ b * ((K - j : ℕ) : ℝ) ^ (-b) :=
      sum_le_sum hterm
    _ = c⁻¹ ^ b * ∑ i ∈ Icc (K - l) K, (i : ℝ) ^ (-b) := by
      rw [← mul_sum, range_eq_Ico,
        sum_Ico_reflect (fun i : ℕ ↦ (i : ℝ) ^ (-b)) 0 (by omega : l + 1 ≤ K + 1),
        Nat.add_sub_add_right, Nat.sub_zero, Ico_add_one_right_eq_Icc]
    _ ≤ c⁻¹ ^ b * ∑ i ∈ Icc H K, (i : ℝ) ^ (-b) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega)) fun _ _ _ ↦
          by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hH (by omega) hb) (by positivity)

/-- The scalar sum for the second family and operation terms through `l`, per determining
point in the proof of Supplement `eq:stopped-density`. The constant depends only on the
slope and the exponent. -/
theorem sum_stopped_powers_le (h : IsCouplingSlope G K c gbar)
    (hH : 1 ≤ H) (hl : l + H ≤ K) {a : ℝ} (ha : 2 < a) :
    ∑ j ∈ range (l + 1), (G j ^ (2 * a - 2) + G j ^ (2 * a + 2)) ≤
      2 * (c⁻¹ ^ (a - 1) * (1 + (a - 2)⁻¹)) * (H : ℝ) ^ (2 - a) := by
  have hsum := h.sum_rpow_le_of_gap hH hl (b := a - 1) (by linarith)
  rw [show a - 1 - 1 = a - 2 by ring, show 1 - (a - 1) = 2 - a by ring] at hsum
  calc
    _ ≤ ∑ j ∈ range (l + 1), 2 * G j ^ (2 * (a - 1)) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjl := mem_range.mp hj
      have hjK : j ≤ K := by omega
      rw [show 2 * (a - 1) = 2 * a - 2 by ring, two_mul (G j ^ (2 * a - 2))]
      exact add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_ge (h.pos j hjK)
        ((h.le_bound j hjK).trans h.bound_le_one) (by linarith))
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

end CoreLean.WilsonLoop.IsCouplingSlope
