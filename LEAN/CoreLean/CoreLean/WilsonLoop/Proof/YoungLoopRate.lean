module

public import CoreLean.WilsonLoop.Proof.PhysicalQuotient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The rate of the attached terms at a young birth — Supplement `prop:dressed-loops-two-runs`

In the comparison of the stopped words of two runs, the attached terms whose oldest contact is born
at the order `b` cost `∑_{i=b}^N U_{b,i}` with `U_{b,i} = f_i + (1 + i - b) w` (Supplement
`eq:attached-distance`), and `lem:loop-recursion` gives `f_i ≤ C (w + r^(i - l))` with a fixed
`r < 1`. A young birth is at least `H/2 - j_q` orders above the lower end `l = K - H` of the
retained interval, and `H = ⌊K^α/8⌋` grows as a power of `K`. Hence `r^(i - l) ≤ w` for large `K`,
and the sum over at most `1 + H/2` orders is at most a constant times `(1 + H)^2 w`, one of the
terms of the number `x^W_K` of `eq:loop-numbers`.

## Main statements

* `Real.pow_le_exp_neg_mul` bounds `q^n` by `exp (-(1 - q) n)` for every nonnegative `q`.
* `ComparisonScales.eventually_mul_exp_neg_rpow_le_comparisonRate`: a multiple of `exp (-c K^β)`,
  `β > 0`, is at most `w` for large `K`; `ComparisonScales.eventually_mul_exp_neg_le_comparisonRate`
  is the case `β = α`.
* `ComparisonScales.eventually_mul_rpow_mul_pow_le_comparisonRate_of_lag` bounds `B K^p r^n`
  by `w` for large `K`, uniformly over the lags `n ≥ H/2 - j`.
* `ComparisonScales.eventually_pow_le_comparisonRate` is the case `B = 1`, `p = 0`.
* `ComparisonScales.eventually_sum_le_loopNumber`: the sum of the `U_{b,i}` over the orders from a
  young birth to the stopping step is at most `(2 C + 1) x^W_K`.

## Implementation notes

The power of the logarithm in `w` is an arbitrary real, so the lower bound of `w` uses
`exists_one_add_log_rpow_le` for the opposite power. Both main estimates choose the threshold for
`K` before the orders and the sequence `f`. The lower bound `i - l ≥ H/2 - j_q` is written
`H ≤ 2 (b - l + j)` in the natural numbers, which involves no rounding of `H/2`.

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `def:close-densities`,
`eq:comparison-scales`, `eq:attached-distance`, `lem:loop-recursion`, `eq:loop-numbers` and
`prop:dressed-loops-two-runs`.
-/

public section

open Filter Finset

/-- The geometric factor in Supplement `lem:loop-recursion` and `eq:fresh-distance` admits
an exponential bound even at `q = 0`. Only nonnegativity is needed for the inequality. -/
theorem Real.pow_le_exp_neg_mul {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    q ^ n ≤ Real.exp (-(1 - q) * n) := by
  rw [mul_comm, Real.exp_nat_mul]
  apply pow_le_pow_left₀ hq
  simpa only [sub_sub_cancel] using Real.one_sub_le_exp_neg (1 - q)

namespace CoreLean.WilsonLoop.ComparisonScales

variable (S : ComparisonScales)

/-- The rate `w = Λ K^(1 - a_*)` of Supplement `eq:comparison-scales` is at least a fixed multiple
of `K^(-a_*)`, for every real power of the logarithm in `Λ`. -/
theorem exists_rpow_neg_aStar_le_comparisonRate :
    ∃ A : ℝ, ∀ K : ℕ, 1 ≤ K → (K : ℝ) ^ (-S.aStar) ≤ A * S.comparisonRate K := by
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le (-S.logPower) one_pos
  refine ⟨A, fun K hK ↦ ?_⟩
  have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK₀ : (0 : ℝ) < K := one_pos.trans_le hK₁
  have hlog : 0 < 1 + Real.log ((K : ℝ) + 2) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ K + 2 by linarith)]
  have hΛ : 0 < S.logFactor K := Real.rpow_pos_of_pos hlog _
  have h := hA K hK₁
  rw [Real.rpow_neg hlog.le, Real.rpow_one, ← logFactor, inv_le_iff_one_le_mul₀ hΛ] at h
  calc (K : ℝ) ^ (-S.aStar) ≤ A * K * S.logFactor K * (K : ℝ) ^ (-S.aStar) :=
        le_mul_of_one_le_left (by positivity) h
    _ = A * (S.logFactor K * ((K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (-S.aStar))) := by
        rw [Real.rpow_one]
        ring
    _ = A * S.comparisonRate K := by rw [← Real.rpow_add hK₀, ← sub_eq_add_neg, comparisonRate]

/-- A stretched exponential is smaller than the rate `w` of Supplement `eq:comparison-scales`:
for `β, c > 0` and every `B`, `B exp (-c K^β) ≤ w` for large `K`. -/
theorem eventually_mul_exp_neg_rpow_le_comparisonRate {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, B * Real.exp (-c * (K : ℝ) ^ β) ≤ S.comparisonRate K := by
  obtain ⟨A, hA⟩ := S.exists_rpow_neg_aStar_le_comparisonRate
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (S.aStar / β) c hc).comp
    ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop)).const_mul (A * |B|)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const one_pos, eventually_ge_atTop 1] with K hK hK₁
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast hK₁
  have hw := S.comparisonRate_nonneg K
  simp only [Function.comp_apply] at hK
  rw [← Real.rpow_mul hK₀.le, mul_div_cancel₀ _ hβ.ne'] at hK
  set E := Real.exp (-c * (K : ℝ) ^ β)
  calc B * E ≤ |B| * E := by gcongr; exact le_abs_self B
    _ = |B| * E * (K : ℝ) ^ S.aStar * (K : ℝ) ^ (-S.aStar) := by
        rw [mul_assoc _ ((K : ℝ) ^ S.aStar), ← Real.rpow_add hK₀, add_neg_cancel, Real.rpow_zero,
          mul_one]
    _ ≤ |B| * E * (K : ℝ) ^ S.aStar * (A * S.comparisonRate K) := by gcongr; exact hA K hK₁
    _ = A * |B| * ((K : ℝ) ^ S.aStar * E) * S.comparisonRate K := by ring
    _ ≤ S.comparisonRate K := mul_le_of_le_one_left hw hK

/-- The exponentials in the length `H ∼ K^α/8` of the retained intervals (Supplement
`def:close-densities`) are smaller than the rate `w` of `eq:comparison-scales`: for `c > 0` and
every `B`, `B exp (-c K^α) ≤ w` for large `K`. -/
theorem eventually_mul_exp_neg_le_comparisonRate {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, B * Real.exp (-c * (K : ℝ) ^ S.α) ≤ S.comparisonRate K :=
  S.eventually_mul_exp_neg_rpow_le_comparisonRate S.α_pos hc B

/-- After a lag `m ≥ H/2 - j`, geometric decay absorbs any fixed power of `K` at the rate
of Supplement `eq:comparison-scales`. This covers both the initial error of `lem:young-constants`
and the geometric term of `lem:loop-recursion`. Half the decay absorbs the power and the other
half gives `w`. -/
theorem eventually_mul_rpow_mul_pow_le_comparisonRate_of_lag {q : ℝ} (j : ℕ)
    (hq : 0 ≤ q) (hq' : q < 1) (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ m : ℕ, S.intervalLength K ≤ 2 * (m + j) →
      B * (K : ℝ) ^ p * q ^ m ≤ S.comparisonRate K := by
  set a := 1 - q
  have ha : 0 < a := sub_pos.mpr hq'
  have hc : 0 < a / 32 := by positivity
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / S.α) _ hc).comp
    ((tendsto_rpow_atTop S.α_pos).comp tendsto_natCast_atTop_atTop)).const_mul |B|
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const one_pos,
    S.eventually_mul_exp_neg_le_comparisonRate hc (Real.exp (a * (j + 1)))] with K hB hw m hm
  simp only [Function.comp_apply] at hB
  rw [← Real.rpow_mul K.cast_nonneg, mul_div_cancel₀ _ S.α_pos.ne'] at hB
  have hlag : (K : ℝ) ^ S.α / 16 ≤ m + (j + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      S.rpow_div_le_of_intervalLength_lt_two_mul (K := K) (n := m + (j + 1)) (by omega)
  set E := Real.exp (-(a / 32) * (K : ℝ) ^ S.α) with hE
  have hpow : q ^ m ≤ E * (Real.exp (a * (j + 1)) * E) := by
    refine (Real.pow_le_exp_neg_mul hq m).trans ?_
    rw [hE, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hlag ha.le]
  calc _ ≤ |B| * (K : ℝ) ^ p * (E * (Real.exp (a * (j + 1)) * E)) := by
        gcongr
        exact le_abs_self B
    _ ≤ Real.exp (a * (j + 1)) * E := by
        rw [← mul_assoc, mul_assoc |B|]
        exact mul_le_of_le_one_left (by positivity) hB
    _ ≤ S.comparisonRate K := hw

/-- The geometric term of Supplement `lem:loop-recursion` at a young birth: for `0 ≤ r < 1` and a
fixed `j`, `r^n ≤ w` for large `K`, uniformly over the lags `n ≥ H/2 - j`. In the proof of
`prop:dressed-loops-two-runs`, `n = i - l ≥ H/2 - j_q`. -/
theorem eventually_pow_le_comparisonRate {r : ℝ} (j : ℕ) (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, S.intervalLength K ≤ 2 * (n + j) → r ^ n ≤ S.comparisonRate K := by
  simpa only [Real.rpow_zero, one_mul] using
    S.eventually_mul_rpow_mul_pow_le_comparisonRate_of_lag j hr hr₁ 1 0

/-- **The attached terms at a young birth** (Supplement `prop:dressed-loops-two-runs`, from
`eq:attached-distance` and `lem:loop-recursion`): if `f i ≤ C (w + r^(i - l))` on `[b, N]`, the sum
of `U_{b,i} = f i + (1 + i - b) w` over `i ∈ [b, N]` is at most `(2 C + 1) x^W_K` for large `K`.
The threshold for `K` depends only on the scales, `r`, `C` and `j`, not on the orders `l`, `b`, `N`
or on `f`.

The birth `b` is young: `N - b ≤ ⌊H/2⌋`, and `b - l ≥ H/2 - j` with `j = j_q`, `N = K - j_q` and
`l = K - H` in the Supplement. -/
theorem eventually_sum_le_loopNumber {r C : ℝ} (j : ℕ) (hr : 0 ≤ r) (hr₁ : r < 1) (hC : 0 ≤ C) :
    ∀ᶠ K : ℕ in atTop, ∀ (l b N : ℕ) (f : ℕ → ℝ),
      N - b ≤ S.youngDepth K → S.intervalLength K ≤ 2 * (b - l + j) →
      (∀ i ∈ Icc b N, f i ≤ C * (S.comparisonRate K + r ^ (i - l))) →
      ∑ i ∈ Icc b N, (f i + (1 + ((i - b : ℕ) : ℝ)) * S.comparisonRate K) ≤
        (2 * C + 1) * S.loopNumber K := by
  filter_upwards [S.eventually_pow_le_comparisonRate j hr hr₁] with K hK l b N f hN hl hf
  have hw := S.comparisonRate_nonneg K
  have hyoung : N - b ≤ S.intervalLength K := hN.trans (Nat.div_le_self _ _)
  set H : ℝ := (S.intervalLength K : ℝ) with hH
  have hterm (i : ℕ) (hi : i ∈ Icc b N) :
      f i + (1 + ((i - b : ℕ) : ℝ)) * S.comparisonRate K ≤
        (2 * C + 1) * ((1 + H) * S.comparisonRate K) := by
    obtain ⟨hbi, hiN⟩ := mem_Icc.1 hi
    have hage : ((i - b : ℕ) : ℝ) ≤ H := by
      rw [hH]
      exact_mod_cast (Nat.sub_le_sub_right hiN b).trans hyoung
    calc _ ≤ C * (S.comparisonRate K + S.comparisonRate K) + (1 + H) * S.comparisonRate K := by
          gcongr
          exact (hf i hi).trans (by gcongr; exact hK _ (by omega))
      _ = 2 * C * (1 * S.comparisonRate K) + (1 + H) * S.comparisonRate K := by ring
      _ ≤ 2 * C * ((1 + H) * S.comparisonRate K) + (1 + H) * S.comparisonRate K := by
          gcongr
          linarith [(S.intervalLength K).cast_nonneg (α := ℝ)]
      _ = _ := by ring
  have hcard : ((Icc b N).card : ℝ) ≤ 1 + H := by
    rw [hH, Nat.card_Icc]
    exact_mod_cast (show N + 1 - b ≤ 1 + S.intervalLength K by omega)
  calc _ ≤ (Icc b N).card • ((2 * C + 1) * ((1 + H) * S.comparisonRate K)) :=
        sum_le_card_nsmul _ _ _ hterm
    _ ≤ (1 + H) * ((2 * C + 1) * ((1 + H) * S.comparisonRate K)) := by
        rw [nsmul_eq_mul]
        gcongr
    _ = (2 * C + 1) * ((1 + H) ^ 2 * S.comparisonRate K) := by ring
    _ ≤ (2 * C + 1) * S.loopNumber K := by
        gcongr
        rw [loopNumber, add_mul, add_assoc]
        exact le_add_of_nonneg_right (by positivity)

end CoreLean.WilsonLoop.ComparisonScales
