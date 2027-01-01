module

public import CoreLean.WilsonLoop.Proof.ComparisonWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic strip below the first retained birth

In the boundary sum of Supplement `lem:young-constants`, the second family on the strip below
`b₀ = K - 4H` is estimated by the individual coupling powers. This file bounds that sum for
any right endpoint at distance at least `H` from `K`, using the slope of [WL] `eq:tube-couplings`.

## Main statements

* `IsCouplingSlope.sum_strip_le` bounds a strip of at most `m` orders by `m c^(-a) H^(-a)`.
* `ComparisonScales.eventually_log_mul_intervalLength_rpow_le` absorbs a fixed multiple of
  `(1 + log (K + 2))^p H^(-u)` in the rate `w` when `α u > a_* - 1`. At `u = a_*`, the case
  `p = 0` also applies to the bound for the operation tail.
* `ComparisonScales.eventually_sum_strip_le` bounds the strip sum by `w`, uniformly over the
  couplings of given slope and all such endpoints, for widths at most a constant times a fixed
  power of the logarithm.

## Implementation notes

Use half the gap in the exponents for the ratio of the logarithmic factors and half for the
constant. The power in `Λ` may be any real number. The strip is a natural interval, so the
left endpoint stops at zero when the width exceeds the right endpoint.

## References

Supplement `def:close-densities`, `eq:comparison-scales`, `lem:young-constants` and [WL]
`eq:tube-couplings`.
-/

public section

open Finset Filter

namespace CoreLean.WilsonLoop

/-- The strip estimate in Supplement `lem:young-constants` before comparison with `w`.
The slope of [WL] `eq:tube-couplings` bounds each summand for any gap `H ≥ 1` and any
nonnegative exponent `a`. -/
theorem IsCouplingSlope.sum_strip_le {G : ℕ → ℝ} {K b m H : ℕ} {c gbar a : ℝ}
    (h : IsCouplingSlope G K c gbar) (hH : 1 ≤ H) (hb : b + H ≤ K) (ha : 0 ≤ a) :
    ∑ j ∈ Ico (b - m) b, G j ^ (2 * a) ≤ (m : ℝ) * (c⁻¹ ^ a * (H : ℝ) ^ (-a)) := by
  have hc := h.slope_pos
  have hH₀ : (0 : ℝ) < H := by exact_mod_cast hH
  have hterm (j : ℕ) (hj : j ∈ Ico (b - m) b) :
      G j ^ (2 * a) ≤ c⁻¹ ^ a * (H : ℝ) ^ (-a) := by
    have hjb := (mem_Ico.mp hj).2
    have hjK : j ≤ K := by omega
    have hdist : (H : ℝ) ≤ K - j :=
      le_sub_iff_add_le.mpr (by exact_mod_cast (show H + j ≤ K by omega))
    have hsq : G j ^ 2 ≤ (c * H)⁻¹ :=
      (le_inv_comm₀ (pow_pos (h.pos j hjK) 2) (by positivity)).2
        ((mul_le_mul_of_nonneg_left hdist hc.le).trans (h.slope_le j hjK))
    rw [Real.rpow_mul (h.pos j hjK).le, Real.rpow_two, Real.rpow_neg hH₀.le,
      ← Real.inv_rpow hH₀.le, ← Real.mul_rpow (by positivity) (by positivity), ← mul_inv]
    exact Real.rpow_le_rpow (sq_nonneg _) hsq ha
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Nat.card_Ico, nsmul_eq_mul]
  gcongr
  exact tsub_tsub_le

namespace ComparisonScales

variable (S : ComparisonScales)

/-- The length `H` in Supplement `def:close-densities` tends to infinity with the cutoff. -/
theorem tendsto_intervalLength : Tendsto S.intervalLength atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (((tendsto_rpow_atTop S.α_pos).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0 : ℝ) < 8))

/-- At any power of `K` strictly below `1 - a_*`, the rate `w` of Supplement
`eq:comparison-scales` absorbs every fixed logarithmic power and constant. -/
theorem eventually_log_mul_rpow_le_comparisonRate {q : ℝ} (hq : q < 1 - S.aStar) (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, B * (1 + Real.log (K + 2)) ^ p * (K : ℝ) ^ q ≤ S.comparisonRate K := by
  let δ := (1 - S.aStar - q) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hq)
  have hsum : δ + δ + q = 1 - S.aStar := by unfold δ; ring
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le (p - S.logPower) hδ
  have hpow := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (|B| * A), eventually_ge_atTop 1] with K hK hK₁
  have hK₁' : (1 : ℝ) ≤ K := by exact_mod_cast hK₁
  have hK₀ := one_pos.trans_le hK₁'
  have hlog : 0 < 1 + Real.log ((K : ℝ) + 2) :=
    add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by linarith))
  have hΛ := S.logFactor_pos K
  have hratio : (1 + Real.log ((K : ℝ) + 2)) ^ p ≤ A * (K : ℝ) ^ δ * S.logFactor K := by
    rw [← div_le_iff₀ hΛ, logFactor, ← Real.rpow_sub hlog]
    exact hA K hK₁'
  change |B| * A ≤ (K : ℝ) ^ δ at hK
  calc
    _ ≤ |B| * (A * (K : ℝ) ^ δ * S.logFactor K) * (K : ℝ) ^ q :=
      mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self B) hratio
        (by positivity) (abs_nonneg _)) (by positivity)
    _ = S.logFactor K * (|B| * A * (K : ℝ) ^ δ * (K : ℝ) ^ q) := by ring
    _ ≤ S.logFactor K * ((K : ℝ) ^ δ * (K : ℝ) ^ δ * (K : ℝ) ^ q) := by gcongr
    _ = S.comparisonRate K := by
      rw [← Real.rpow_add hK₀, ← Real.rpow_add hK₀, hsum, comparisonRate]

/-- The power saving for the strip and the operation tail in Supplement `lem:young-constants`.
For `u = a_*` the strict gap is part of `def:close-densities`. -/
theorem eventually_log_mul_intervalLength_rpow_le {u : ℝ}
    (hu : S.aStar - 1 < S.α * u) (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, B * (1 + Real.log (K + 2)) ^ p *
      (S.intervalLength K : ℝ) ^ (-u) ≤ S.comparisonRate K := by
  have hu₀ : 0 < u :=
    pos_of_mul_pos_right (lt_trans (by linarith [S.two_lt_aStar]) hu) S.α_pos.le
  have hq : S.α * (-u) < 1 - S.aStar := by linarith
  filter_upwards [S.eventually_log_mul_rpow_le_comparisonRate hq (|B| * 16 ^ u) p,
    S.tendsto_intervalLength.eventually_ge_atTop 1, eventually_gt_atTop 0] with K hw hH hK
  have hfloor : (K : ℝ) ^ S.α / 16 ≤ S.intervalLength K := by
    have hH' : (1 : ℝ) ≤ S.intervalLength K := by exact_mod_cast hH
    linarith [S.lt_intervalLength_add_one K]
  have hpower : (S.intervalLength K : ℝ) ^ (-u) ≤ 16 ^ u * (K : ℝ) ^ (S.α * (-u)) := by
    calc
      _ ≤ ((K : ℝ) ^ S.α / 16) ^ (-u) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hfloor (neg_nonpos.mpr hu₀.le)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul K.cast_nonneg,
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
  have hlog : 0 < 1 + Real.log ((K : ℝ) + 2) :=
    add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by linarith [K.cast_nonneg (α := ℝ)]))
  calc
    _ ≤ |B| * (1 + Real.log (K + 2)) ^ p * (16 ^ u * (K : ℝ) ^ (S.α * (-u))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) hpower
        (by positivity) (by positivity)
    _ = |B| * 16 ^ u * (1 + Real.log (K + 2)) ^ p * (K : ℝ) ^ (S.α * (-u)) := by ring
    _ ≤ _ := hw

/-- The logarithmic strip of Supplement `lem:young-constants`, with `p = 1` for the strip below
`b₀` of `def:close-densities`. The threshold for `K` is independent of the couplings with given
slope, the endpoint `b` and the width `m`. -/
theorem eventually_sum_strip_le {c : ℝ} (hc : 0 < c) (D p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ {G : ℕ → ℝ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ b m : ℕ, b + S.intervalLength K ≤ K →
      (m : ℝ) ≤ D * (1 + Real.log (K + 2)) ^ p →
      ∑ j ∈ Ico (b - m) b, G j ^ (2 * S.aStar) ≤ S.comparisonRate K := by
  have ha : 0 ≤ S.aStar := by linarith [S.two_lt_aStar]
  filter_upwards [S.eventually_log_mul_intervalLength_rpow_le (u := S.aStar) S.sub_one_lt_mul
    (D * c⁻¹ ^ S.aStar) p, S.tendsto_intervalLength.eventually_ge_atTop 1]
      with K hw hH G gbar hG b m hb hm
  calc
    _ ≤ (m : ℝ) * (c⁻¹ ^ S.aStar * (S.intervalLength K : ℝ) ^ (-S.aStar)) :=
      hG.sum_strip_le hH hb ha
    _ ≤ D * (1 + Real.log (K + 2)) ^ p *
        (c⁻¹ ^ S.aStar * (S.intervalLength K : ℝ) ^ (-S.aStar)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = D * c⁻¹ ^ S.aStar * (1 + Real.log (K + 2)) ^ p *
        (S.intervalLength K : ℝ) ^ (-S.aStar) := by ring
    _ ≤ _ := hw

end ComparisonScales

end CoreLean.WilsonLoop
