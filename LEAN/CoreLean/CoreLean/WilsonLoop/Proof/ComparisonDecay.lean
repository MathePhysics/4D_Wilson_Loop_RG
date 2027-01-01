module

public import CoreLean.WilsonLoop.Proof.ComparisonWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential decay in the comparison of two runs

The length `H` of a retained interval in Supplement `def:close-densities` grows sublinearly
in the cutoff `K`. This leaves exponential decay even after counting every cell at an order
within `H` of the stopping order. The rate for comparison is `w = Λ K^(1 - a_*)` from
`eq:comparison-scales`.

## Main statements

* `eventually_exp_intervalLength_sub_mul_le` bounds `B K^p exp (D H - c K)` by `w`.
* `eventually_full_count_le_comparisonRate` absorbs the full cell count and the number of
  orders in the proof of `prop:two-run-stopping`.
* `eventually_logFactor_mul_pow_le` absorbs the late geometric terms of `lem:young-constants`
  with the factor `Λ` and any fixed power of `K`.

## Implementation notes

The threshold for `K` precedes the choice of orders. The estimates concern the scalar factors
only. The comparison on a Schwarz disc and the geometric count of cells are separate steps
in the proof of `eq:stopped-density`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop.ComparisonScales

open Filter

variable (S : ComparisonScales)

/-- Sublinear growth of the interval of Supplement `def:close-densities`, as used in the
proof of `prop:two-run-stopping`. -/
private theorem eventually_mul_intervalLength_le {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ K : ℕ in atTop, D * S.intervalLength K ≤ c * K := by
  have hlim := ((tendsto_rpow_neg_atTop (sub_pos.mpr S.α_lt_one)).comp
    tendsto_natCast_atTop_atTop).const_mul (|D| / 8)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const hc, eventually_gt_atTop 0] with K hK hK₀
  have hK' : (K : ℝ) ≠ 0 := by positivity
  calc D * S.intervalLength K ≤ |D| * ((K : ℝ) ^ S.α / 8) :=
        mul_le_mul (le_abs_self D) (S.intervalLength_le K) (Nat.cast_nonneg _) (abs_nonneg _)
    _ = |D| / 8 * (K : ℝ) ^ (-(1 - S.α)) * K := by
        rw [neg_sub, mul_assoc, ← Real.rpow_add_one hK', sub_add_cancel]
        ring
    _ ≤ c * K := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)

/-- The exponential error in Supplement `prop:two-run-stopping` remains below the rate
of `eq:comparison-scales` after multiplication by a fixed power of `K` and an exponential
in the length of the retained interval. -/
theorem eventually_exp_intervalLength_sub_mul_le {c : ℝ} (hc : 0 < c) (D p B : ℝ) :
    ∀ᶠ K : ℕ in atTop, B * (K : ℝ) ^ p *
      Real.exp (D * S.intervalLength K - c * K) ≤ S.comparisonRate K := by
  have hc₄ : 0 < c / 4 := by positivity
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p _ hc₄).comp
    tendsto_natCast_atTop_atTop).const_mul |B|
  rw [mul_zero] at hlim
  filter_upwards [S.eventually_mul_intervalLength_le (half_pos hc) D,
    hlim.eventually_le_const one_pos,
    S.eventually_mul_exp_neg_rpow_le_comparisonRate one_pos hc₄ 1] with K hH hB hw
  rw [one_mul, Real.rpow_one] at hw
  -- Half the decay covers the interval, a quarter covers the power, and a quarter gives w.
  calc _ ≤ |B| * (K : ℝ) ^ p * Real.exp (D * S.intervalLength K - c * K) := by
        gcongr
        exact le_abs_self B
    _ ≤ |B| * (K : ℝ) ^ p * Real.exp (-(c / 4) * K + -(c / 4) * K) := by
        gcongr
        linarith only [hH]
    _ ≤ Real.exp (-(c / 4) * K) := by
        rw [Real.exp_add, ← mul_assoc, mul_assoc |B|]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hB
    _ ≤ S.comparisonRate K := hw

/-- The full count in Supplement `prop:two-run-stopping` after varying the stopped argument
in `eq:stopped-density`. The fixed factor `N_q^4` can enter `B`, and `1 + H` allows for all
orders with `K - H < j ≤ N ≤ K`. Only the lag bound `N - j ≤ H` is needed here. -/
theorem eventually_full_count_le_comparisonRate {c : ℝ} (hc : 0 < c)
    {L : ℝ} (hL : 1 ≤ L) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ N j : ℕ, N - j ≤ S.intervalLength K →
      B * (1 + S.intervalLength K) * L ^ (4 * (N - j)) * Real.exp (-c * K) ≤
        S.comparisonRate K := by
  filter_upwards [S.eventually_exp_intervalLength_sub_mul_le hc (4 * Real.log L) 1 (2 * |B|),
    S.eventually_mul_intervalLength_le one_pos 1, eventually_ge_atTop 1] with K hK hH hK₁ N j hj
  have hK₁' : (1 : ℝ) ≤ K := by exact_mod_cast hK₁
  have hcount : 1 + (S.intervalLength K : ℝ) ≤ 2 * K := by linarith only [hK₁', hH]
  have hcells : L ^ (4 * (N - j)) ≤ Real.exp (4 * Real.log L * S.intervalLength K) := by
    calc _ ≤ L ^ (4 * S.intervalLength K) := by gcongr
      _ = Real.exp (((4 * S.intervalLength K : ℕ) : ℝ) * Real.log L) := by
          rw [Real.exp_nat_mul, Real.exp_log (one_pos.trans_le hL)]
      _ = _ := by push_cast; ring_nf
  calc _ ≤ |B| * (2 * K) * Real.exp (4 * Real.log L * S.intervalLength K) *
        Real.exp (-c * K) := by
        gcongr
        exact le_abs_self B
    _ = 2 * |B| * (K : ℝ) ^ (1 : ℝ) *
        Real.exp (4 * Real.log L * S.intervalLength K - c * K) := by
        rw [Real.rpow_one, sub_eq_add_neg, ← neg_mul, Real.exp_add]
        ring
    _ ≤ S.comparisonRate K := hK

/-- The late geometric terms in the proof of Supplement `lem:young-constants` are at most
`w` for large `K`, uniformly for `K ≤ 4 n`. The logarithmic factor of `eq:comparison-scales`
may have any real power. -/
theorem eventually_logFactor_mul_pow_le {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K ≤ 4 * n →
      B * (K : ℝ) ^ p * S.logFactor K * t ^ n ≤ S.comparisonRate K := by
  -- Use a positive geometric majorant even when t = 0.
  set r := (1 + t) / 2
  have hr : 0 < r := by positivity
  have htr : t ≤ r := by dsimp [r]; linarith
  set d := -Real.log r
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hr (by dsimp [r]; linarith))
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le S.logPower one_pos
  filter_upwards [S.eventually_exp_intervalLength_sub_mul_le (c := d / 4) (by positivity)
    0 (p + 1) (|B| * A), eventually_ge_atTop 1] with K hK hK₁ n hn
  have hK₁' : (1 : ℝ) ≤ K := by exact_mod_cast hK₁
  have hK₀ := one_pos.trans_le hK₁'
  have hΛ := S.logFactor_nonneg K
  have hΛK : S.logFactor K ≤ A * K := by
    simpa only [logFactor, Real.rpow_one] using hA K hK₁'
  have hgeom : t ^ n ≤ Real.exp (-(d / 4) * K) := by
    have hn' : (K : ℝ) ≤ 4 * n := by exact_mod_cast hn
    calc t ^ n ≤ r ^ n := by gcongr
      _ = Real.exp (n * -d) := by rw [Real.exp_nat_mul, neg_neg, Real.exp_log hr]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hn' hd.le])
  calc _ ≤ |B| * (K : ℝ) ^ p * S.logFactor K * Real.exp (-(d / 4) * K) := by
        gcongr
        exact le_abs_self B
    _ ≤ |B| * (K : ℝ) ^ p * (A * K) * Real.exp (-(d / 4) * K) := by gcongr
    _ = |B| * A * (K : ℝ) ^ (p + 1) * Real.exp (0 * S.intervalLength K - d / 4 * K) := by
        rw [Real.rpow_add_one hK₀.ne', zero_mul, zero_sub, neg_mul]
        ring
    _ ≤ S.comparisonRate K := hK

end CoreLean.WilsonLoop.ComparisonScales
