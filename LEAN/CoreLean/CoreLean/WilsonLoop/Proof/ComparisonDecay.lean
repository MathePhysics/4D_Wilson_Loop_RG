module

public import CoreLean.WilsonLoop.Proof.YoungLoopRate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential decay in the comparison of two runs

The length `H` of a retained interval in Supplement `def:close-densities` grows sublinearly
in the cutoff `K`. This leaves exponential decay even after counting every cell at an order
within `H` of the stopping order. The rate for comparison is `w = Λ K^(1 - a_*)` from
`eq:comparison-scales`.

## Main statements

* `pow_le_exp_neg_of_le_four_mul` bounds `q^n` by `exp (-(1 - q) K / 4)` for `K ≤ 4 n`.
* `isLittleO_intervalLength` gives `H = o(K)`.
* `eventually_mul_intervalLength_mul_log_rpow_le` bounds `D (1 + H) (1 + log (K + 2))^p` by `c K`.
* `eventually_exp_intervalLength_sub_mul_le_comparisonRate` bounds `B K^p exp (D H - c K)` by `w`.
* `eventually_full_count_le_comparisonRate` absorbs the full cell count and the number of
  orders in the proof of `prop:two-run-stopping`.
* `eventually_logFactor_mul_pow_le_comparisonRate` absorbs `B K^p Λ t^n` for `K ≤ 4 n`.
* `eventually_logFactor_mul_succ_pow_le_comparisonRate` bounds `Λ (n + 2) t^(n + 1)` by `w`
  for every `n` with `K ≤ 4 n`.
* `eventually_sum_logFactor_mul_succ_mul_pow_le_of_le_four_mul` bounds the sum of
  `Λ (i + 1) t^i` on any interval starting at `n` with `K ≤ 4 n`.
  `eventually_sum_logFactor_mul_succ_mul_pow_le_comparisonRate` applies it to the late
  orders of `lem:young-constants`.

## Implementation notes

The threshold for `K` precedes the choice of orders. The estimates concern the scalar factors
only. The comparison on a Schwarz disc and the geometric count of cells are separate steps
in the proof of `eq:stopped-density`.

## References

Supplement `def:close-densities`, `eq:comparison-scales`, `lem:young-constants`,
`eq:fresh-distance`, `prop:two-run-stopping`. [WL] `eq:tested-quantities`.
-/

public section

/-- The geometric factor in [WL] `eq:tested-quantities` and Supplement `eq:fresh-distance`
has an exponential bound in the cutoff for `K ≤ 4 n`. At `q = 1` both sides are one. -/
theorem CoreLean.WilsonLoop.pow_le_exp_neg_of_le_four_mul {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {K n : ℕ} (hn : K ≤ 4 * n) :
    q ^ n ≤ Real.exp (-((1 - q) / 4 * K)) := by
  have hn' : (K : ℝ) ≤ 4 * n := by exact_mod_cast hn
  refine (Real.pow_le_exp_neg_mul hq n).trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr hq')]

namespace CoreLean.WilsonLoop.ComparisonScales

open Asymptotics Filter Finset

variable (S : ComparisonScales)

/-- The retained length of Supplement `def:close-densities` satisfies `H = o(K)`, as used
in the full cell count of `prop:two-run-stopping`. -/
theorem isLittleO_intervalLength :
    (fun K ↦ (S.intervalLength K : ℝ)) =o[atTop] fun K : ℕ ↦ (K : ℝ) := by
  refine IsLittleO.of_bound fun c hc ↦ ?_
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr S.α_lt_one)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_le_const hc, eventually_gt_atTop 0] with K hK hK₀
  have hK' : (K : ℝ) ≠ 0 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (S.intervalLength K : ℝ) ≤ (K : ℝ) ^ S.α :=
        (S.intervalLength_le K).trans (div_le_self (by positivity) (by norm_num))
    _ = (K : ℝ) ^ (-(1 - S.α)) * K := by
        rw [neg_sub, ← Real.rpow_add_one hK', sub_add_cancel]
    _ ≤ c * K := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)

/-- In Supplement `prop:two-run-stopping`, any fixed multiple of the retained length
eventually costs at most `c K` for any `c > 0`. -/
theorem eventually_mul_intervalLength_le {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ K : ℕ in atTop, D * S.intervalLength K ≤ c * K := by
  filter_upwards [(S.isLittleO_intervalLength.const_mul_left D).bound hc] with K hK
  rw [Real.norm_of_nonneg (Nat.cast_nonneg K)] at hK
  exact (Real.le_norm_self _).trans hK

/-- The logarithmic cost `O((1 + H) (1 + N_*) log K) = o(K)` of Supplement
`sec:composition-comparisons`, for any fixed power of the logarithm. -/
theorem eventually_mul_intervalLength_mul_log_rpow_le {c : ℝ} (hc : 0 < c) (D p : ℝ) :
    ∀ᶠ K : ℕ in atTop,
      D * (1 + S.intervalLength K) * (1 + Real.log (K + 2)) ^ p ≤ c * K := by
  set ε := (1 - S.α) / 2 with hε_def
  have hε : 0 < ε := half_pos (sub_pos.mpr S.α_lt_one)
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le p hε
  have hpow := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (2 * |D| * A / c), eventually_ge_atTop 1] with K hK hK₁
  have hK₁' : (1 : ℝ) ≤ K := by exact_mod_cast hK₁
  have hK₀ := one_pos.trans_le hK₁'
  have hlog : 0 ≤ Real.log ((K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hH : 1 + (S.intervalLength K : ℝ) ≤ 2 * (K : ℝ) ^ S.α := by
    linarith [S.intervalLength_le K, Real.one_le_rpow hK₁' S.α_pos.le]
  rw [Function.comp_apply, div_le_iff₀ hc] at hK
  -- One factor K^ε absorbs the logarithm, the other the constant.
  calc D * (1 + S.intervalLength K) * (1 + Real.log (K + 2)) ^ p
      ≤ |D| * (2 * (K : ℝ) ^ S.α) * (A * (K : ℝ) ^ ε) := by
        gcongr
        exacts [le_abs_self D, hA K hK₁']
    _ = 2 * |D| * A * ((K : ℝ) ^ S.α * (K : ℝ) ^ ε) := by ring
    _ ≤ (K : ℝ) ^ ε * c * ((K : ℝ) ^ S.α * (K : ℝ) ^ ε) := by gcongr
    _ = c * (K : ℝ) ^ (ε + S.α + ε) := by
        rw [Real.rpow_add hK₀, Real.rpow_add hK₀]
        ring
    _ = c * K := by
        rw [show ε + S.α + ε = 1 by rw [hε_def]; ring, Real.rpow_one]

/-- The exponential error in Supplement `prop:two-run-stopping` remains below the rate
of `eq:comparison-scales` after multiplication by a fixed power of `K` and an exponential
in the length of the retained interval. -/
theorem eventually_exp_intervalLength_sub_mul_le_comparisonRate {c : ℝ} (hc : 0 < c) (D p B : ℝ) :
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
  filter_upwards [S.eventually_exp_intervalLength_sub_mul_le_comparisonRate hc
    (4 * Real.log L) 1 (2 * |B|),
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
theorem eventually_logFactor_mul_pow_le_comparisonRate {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K ≤ 4 * n →
      B * (K : ℝ) ^ p * S.logFactor K * t ^ n ≤ S.comparisonRate K := by
  set d := 1 - t
  have hd : 0 < d := sub_pos.mpr ht'
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le S.logPower one_pos
  filter_upwards [S.eventually_exp_intervalLength_sub_mul_le_comparisonRate (c := d / 4)
    (by positivity) 0 (p + 1) (|B| * A), eventually_ge_atTop 1] with K hK hK₁ n hn
  have hK₁' : (1 : ℝ) ≤ K := by exact_mod_cast hK₁
  have hK₀ := one_pos.trans_le hK₁'
  have hΛ := S.logFactor_nonneg K
  have hΛK : S.logFactor K ≤ A * K := by
    simpa only [logFactor, Real.rpow_one] using hA K hK₁'
  have hgeom : t ^ n ≤ Real.exp (-(d / 4 * K)) := pow_le_exp_neg_of_le_four_mul ht ht'.le hn
  calc _ ≤ |B| * (K : ℝ) ^ p * S.logFactor K * Real.exp (-(d / 4 * K)) := by
        gcongr
        exact le_abs_self B
    _ ≤ |B| * (K : ℝ) ^ p * (A * K) * Real.exp (-(d / 4 * K)) := by gcongr
    _ = |B| * A * (K : ℝ) ^ (p + 1) * Real.exp (0 * S.intervalLength K - d / 4 * K) := by
        rw [Real.rpow_add_one hK₀.ne', zero_mul, zero_sub]
        ring
    _ ≤ S.comparisonRate K := hK

/-- The geometric part of Supplement `eq:comparison-scales` sums to at most `w` on
any interval starting at `n` with `K ≤ 4 n`. -/
theorem eventually_sum_logFactor_mul_succ_mul_pow_le_of_le_four_mul {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n N : ℕ, K ≤ 4 * n →
      ∑ i ∈ Icc n N, S.logFactor K * (i + 1) * t ^ i ≤ S.comparisonRate K := by
  -- Split t^i into a summable weight and a geometric factor uniform on the tail.
  set r := √t
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ht ht'
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr])
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hs
  filter_upwards [S.eventually_logFactor_mul_pow_le_comparisonRate hr hr' (1 / (1 - r) ^ 2) 0]
    with K hK n N hn
  specialize hK n hn
  rw [Real.rpow_zero, mul_one] at hK
  have hΛ := S.logFactor_nonneg K
  calc _ ≤ ∑ i ∈ Icc n N, ((i : ℝ) + 1) * r ^ i * S.logFactor K * r ^ n := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [← Real.sq_sqrt ht, sq, mul_pow]
        calc _ = ((i : ℝ) + 1) * r ^ i * S.logFactor K * r ^ i := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr hr'.le (mem_Icc.mp hi).1) (by positivity)
    _ ≤ 1 / (1 - r) ^ 2 * S.logFactor K * r ^ n := by
        rw [← sum_mul, ← sum_mul]
        gcongr
        exact sum_le_hasSum _ (fun _ _ ↦ by positivity) hs
    _ ≤ S.comparisonRate K := hK

/-- For `0 ≤ t < 1`, the geometric part of the next weight in Supplement
`eq:comparison-scales` is eventually at most `w`, uniformly for `K ≤ 4 n`.
The same factor occurs in the estimate for `eq:fresh-distance` in `lem:young-constants`
and in [WL] `eq:recursion-solution` at the common order in Supplement `prop:two-run-stopping`. -/
theorem eventually_logFactor_mul_succ_pow_le_comparisonRate {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K ≤ 4 * n →
      S.logFactor K * (n + 2) * t ^ (n + 1) ≤ S.comparisonRate K := by
  filter_upwards [S.eventually_sum_logFactor_mul_succ_mul_pow_le_of_le_four_mul ht ht']
    with K hK n hn
  simpa only [Icc_self, sum_singleton, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    using hK (n + 1) (n + 1) (by omega)

/-- The geometric part of the next weight in Supplement `eq:comparison-scales` is
eventually at most `w` for `K ≤ 4 n` and `n ≤ K`. -/
@[deprecated eventually_logFactor_mul_succ_pow_le_comparisonRate +typeChanged
  (since := "2027-01-01")]
theorem eventually_logFactor_mul_succ_pow_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K ≤ 4 * n → n ≤ K →
      S.logFactor K * (n + 2) * t ^ (n + 1) ≤ S.comparisonRate K :=
  (S.eventually_logFactor_mul_succ_pow_le_comparisonRate ht ht').mono fun _ hK n hn _ ↦ hK n hn

/-- The geometric part `Λ (i + 1) t^i` of Supplement `eq:comparison-scales` sums to at
most `w` from any order `n ≥ J - H - 1` of `lem:young-constants`, where `J = ⌊K/2⌋`.
The threshold is uniform in both endpoints, even for `N > K`. -/
theorem eventually_sum_logFactor_mul_succ_mul_pow_le_comparisonRate {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n N : ℕ, K / 2 - S.intervalLength K - 1 ≤ n →
      ∑ i ∈ Icc n N, S.logFactor K * (i + 1) * t ^ i ≤ S.comparisonRate K := by
  filter_upwards [S.eventually_sum_logFactor_mul_succ_mul_pow_le_of_le_four_mul ht ht',
    S.eventually_mul_intervalLength_le one_pos 8, eventually_ge_atTop 12] with K hK hH h₀ n N hn
  rw [one_mul] at hH
  have : 8 * S.intervalLength K ≤ K := by exact_mod_cast hH
  exact hK n N (by omega)

/-- The geometric term of Supplement `eq:comparison-scales` is at most `w` throughout
the late range `n ≥ J - H - 1` of `lem:young-constants`. -/
theorem eventually_logFactor_mul_succ_mul_pow_le_comparisonRate {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K / 2 - S.intervalLength K - 1 ≤ n →
      S.logFactor K * (n + 1) * t ^ n ≤ S.comparisonRate K := by
  filter_upwards [S.eventually_sum_logFactor_mul_succ_mul_pow_le_comparisonRate ht ht']
    with K hK n hn
  simpa only [Icc_self, sum_singleton] using hK n n hn

@[deprecated (since := "2027-01-01")]
alias eventually_exp_intervalLength_sub_mul_le :=
  eventually_exp_intervalLength_sub_mul_le_comparisonRate

@[deprecated (since := "2027-01-01")]
alias eventually_logFactor_mul_pow_le := eventually_logFactor_mul_pow_le_comparisonRate

end CoreLean.WilsonLoop.ComparisonScales
