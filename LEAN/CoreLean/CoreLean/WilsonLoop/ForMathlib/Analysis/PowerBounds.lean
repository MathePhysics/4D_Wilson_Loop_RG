module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.PSeries
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.InvSqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Logarithms, exponentials and geometric sums against powers

Elementary bounds for the sizes `g² (log g⁻²)^p` and `exp(-a (log g⁻²)^q)` of the steps of a
renormalisation group, `g ∈ (0, 1]` a coupling, and for sums over scales `L^m`.  The logarithm of
`g⁻²` is written `log (g ^ (-2 : ℤ))`.

## Main statements

* `Real.log_inv_sq_eq_log_zpow`: the other form `log (g ^ 2)⁻¹` of the logarithm.
* `Real.log_inv_sq_nonneg`, `Real.log_zpow_neg_two_nonneg`: `log g⁻² ≥ 0` for `|g| ≤ 1`.
* `Real.exists_one_add_log_rpow_mul_rpow_le`: `(1 + log g⁻²)^p g^δ ≤ A` for `p ≥ 0`, `δ > 0`.
* `Real.tendsto_pow_mul_one_add_log_rpow`: `g^k (1 + log g⁻²)^p → 0` as `g → 0⁺`, for `k ≥ 1`.
* `Real.exists_sq_mul_one_add_log_rpow_le`: `g² (1 + log g⁻²)^p` is increasing in `g` up to a
  constant: it is at most `A u² (1 + log u⁻²)^p` for `g ≤ C u`; and
  `Real.exists_mul_one_add_log_rpow_le`, the same for `g (1 + log g⁻²)^p`.
* `Real.exists_exp_neg_log_rpow_le`: `exp(-a (log g⁻²)^q) ≤ A g^{2m}` for `a > 0`, `q > 1` and
  every `m`.
* `Real.mul_exp_neg_le_inv`: `a e^{-y} ≤ 2 δ⁻² a⁻¹` for `y ≥ δ a`.
* `Real.sum_Icc_inv_pow_sub_le`: `∑_{1 ≤ j ≤ n} L^{-(m - j)} ≤ 2` for `n ≤ m` and `L ≥ 2`.
-/

public section

open Filter Finset

open scoped Topology

namespace Real

/-! ### Powers of the logarithm of an inverse square -/

/-- The two forms of `log g⁻²`. -/
theorem log_inv_sq_eq_log_zpow (g : ℝ) : log (g ^ 2)⁻¹ = log (g ^ (-2 : ℤ)) := by
  rw [zpow_neg, zpow_ofNat]

/-- `log g⁻² ≥ 0` for `|g| ≤ 1`, in the form `log (g ^ 2)⁻¹` (with `log 0 = 0` at `g = 0`). -/
theorem log_inv_sq_nonneg {g : ℝ} (hg : |g| ≤ 1) : 0 ≤ log (g ^ 2)⁻¹ := by
  rw [log_inv, neg_nonneg]
  exact log_nonpos (sq_nonneg g) ((sq_le_one_iff_abs_le_one g).2 hg)

/-- `log g⁻² ≥ 0` for `0 < g ≤ 1`: `log_inv_sq_nonneg` in the form `log (g ^ (-2 : ℤ))`. -/
theorem log_zpow_neg_two_nonneg {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 0 ≤ log (g ^ (-2 : ℤ)) :=
  log_inv_sq_eq_log_zpow g ▸ log_inv_sq_nonneg (abs_le.2 ⟨by linarith, hg1⟩)

/-- **A power of the logarithm is negligible against a power**: for `p ≥ 0` and `δ > 0` there is
`A ≥ 0` with `(1 + log g⁻²)^p g^δ ≤ A` for `0 < g ≤ 1`. -/
theorem exists_one_add_log_rpow_mul_rpow_le {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → (1 + log (g ^ (-2 : ℤ))) ^ p * g ^ δ ≤ A := by
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le p (half_pos hδ)
  have key : ∀ g : ℝ, 0 < g → g ≤ 1 → (1 + log (g ^ (-2 : ℤ))) ^ p * g ^ δ ≤ A := by
    intro g hg hg1
    have hx : 1 ≤ g ^ (-2 : ℤ) := one_le_zpow_of_nonpos₀ hg hg1 (by norm_num)
    have hl := log_zpow_neg_two_nonneg hg hg1
    have h1 : (1 + log (g ^ (-2 : ℤ))) ^ p ≤ A * (g ^ (-2 : ℤ)) ^ (δ / 2) :=
      (rpow_le_rpow (by linarith) (by gcongr; linarith) hp).trans (hA _ hx)
    have h2 : (g ^ (-2 : ℤ)) ^ (δ / 2) * g ^ δ = 1 := by
      rw [← rpow_intCast, ← rpow_mul hg.le, ← rpow_add hg]
      push_cast
      rw [show -2 * (δ / 2) + δ = 0 by ring, rpow_zero]
    calc _ ≤ A * (g ^ (-2 : ℤ)) ^ (δ / 2) * g ^ δ := by gcongr
      _ = A := by rw [mul_assoc, h2, mul_one]
  refine ⟨A, le_trans ?_ (key 1 one_pos le_rfl), key⟩
  simp

/-- `g^k (1 + log g⁻²)^p` tends to zero as `g → 0⁺`, for `k ≥ 1` and `p ≥ 0`. -/
theorem tendsto_pow_mul_one_add_log_rpow {k : ℕ} (hk : k ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun g : ℝ ↦ g ^ k * (1 + log (g ^ (-2 : ℤ))) ^ p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, -, hA⟩ := exists_one_add_log_rpow_mul_rpow_le hp one_half_pos
  have h0 : Tendsto (fun g : ℝ ↦ A * g ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun g : ℝ ↦ A * g ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (A * 0 ^ (1 / 2 : ℝ))) :=
      (Real.continuousAt_rpow_const _ _ (.inr (by norm_num))).tendsto.const_mul A
    rw [zero_rpow (by norm_num), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  all_goals
    filter_upwards [Ioc_mem_nhdsGT one_pos] with g hg
    have hl := log_zpow_neg_two_nonneg hg.1 hg.2
    have hg0 := hg.1
  · positivity
  · have h1 : g ^ k ≤ g := pow_le_of_le_one hg0.le hg.2 hk
    have h2 : g = g ^ (1 / 2 : ℝ) * g ^ (1 / 2 : ℝ) := by
      rw [← rpow_add hg0]
      norm_num
    calc _ ≤ g * (1 + log (g ^ (-2 : ℤ))) ^ p := by gcongr
      _ = (1 + log (g ^ (-2 : ℤ))) ^ p * g ^ (1 / 2 : ℝ) * g ^ (1 / 2 : ℝ) := by
        nth_rewrite 1 [h2]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA g hg0 hg.2) (by positivity)

/-- **`g² (1 + log g⁻²)^p` is increasing up to a constant**: for `p ≥ 0` and `C` there is `A ≥ 0`
with `g² (1 + log g⁻²)^p ≤ A u² (1 + log u⁻²)^p` for `g, u ∈ (0, 1]` with `g ≤ C u`. -/
theorem exists_sq_mul_one_add_log_rpow_le {p : ℝ} (hp : 0 ≤ p) (C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g u : ℝ, 0 < g → g ≤ 1 → 0 < u → u ≤ 1 → g ≤ C * u →
      g ^ 2 * (1 + log (g ^ (-2 : ℤ))) ^ p ≤ A * (u ^ 2 * (1 + log (u ^ (-2 : ℤ))) ^ p) := by
  obtain ⟨A, hA0, hA⟩ := exists_one_add_log_rpow_mul_rpow_le hp two_pos
  refine ⟨A + C ^ 2, by positivity, fun g u hg hg1 hu hu1 hgu ↦ ?_⟩
  have hlg := log_zpow_neg_two_nonneg hg hg1
  have hlu := log_zpow_neg_two_nonneg hu hu1
  have h0 : 0 ≤ (1 + log (u ^ (-2 : ℤ))) ^ p := by positivity
  rcases le_total g u with h | h
  · -- with `t = g / u ≤ 1`, `log g⁻² = log u⁻² + log t⁻²`
    have ht : 0 < g / u := div_pos hg hu
    have ht1 : g / u ≤ 1 := (div_le_one hu).2 h
    have hlt := log_zpow_neg_two_nonneg ht ht1
    have e : log (g ^ (-2 : ℤ)) = log (u ^ (-2 : ℤ)) + log ((g / u) ^ (-2 : ℤ)) := by
      rw [← log_mul (by positivity) (by positivity), ← mul_zpow, mul_div_cancel₀ g hu.ne']
    have hAt := hA _ ht ht1
    rw [rpow_two] at hAt
    calc g ^ 2 * (1 + log (g ^ (-2 : ℤ))) ^ p
        ≤ g ^ 2 * ((1 + log (u ^ (-2 : ℤ))) * (1 + log ((g / u) ^ (-2 : ℤ)))) ^ p := by
          gcongr
          rw [e]
          nlinarith
      _ = (1 + log ((g / u) ^ (-2 : ℤ))) ^ p * (g / u) ^ 2 *
            (u ^ 2 * (1 + log (u ^ (-2 : ℤ))) ^ p) := by
          rw [mul_rpow (by linarith) (by linarith)]
          field_simp
      _ ≤ (A + C ^ 2) * (u ^ 2 * (1 + log (u ^ (-2 : ℤ))) ^ p) := by
          gcongr
          exact hAt.trans (le_add_of_nonneg_right (sq_nonneg C))
  · calc g ^ 2 * (1 + log (g ^ (-2 : ℤ))) ^ p
        ≤ (C * u) ^ 2 * (1 + log (u ^ (-2 : ℤ))) ^ p := by
          gcongr ?_ ^ 2 * (1 + ?_) ^ p
          exact log_zpow_le_log_zpow_of_nonpos (by norm_num) hu h
      _ = C ^ 2 * (u ^ 2 * (1 + log (u ^ (-2 : ℤ))) ^ p) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left hA0

/-- **`g (1 + log g⁻²)^p` is increasing up to a constant**: `Real.exists_sq_mul_one_add_log_rpow_le`
at the exponent `2p`. -/
theorem exists_mul_one_add_log_rpow_le {p : ℝ} (hp : 0 ≤ p) (C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g u : ℝ, 0 < g → g ≤ 1 → 0 < u → u ≤ 1 → g ≤ C * u →
      g * (1 + log (g ^ (-2 : ℤ))) ^ p ≤ A * (u * (1 + log (u ^ (-2 : ℤ))) ^ p) := by
  obtain ⟨A, hA0, hA⟩ := exists_sq_mul_one_add_log_rpow_le (mul_nonneg hp zero_le_two) C
  refine ⟨√A, sqrt_nonneg A, fun g u hg hg1 hu hu1 hgu ↦ ?_⟩
  have hlg := log_zpow_neg_two_nonneg hg hg1
  have hlu := log_zpow_neg_two_nonneg hu hu1
  have h := hA g u hg hg1 hu hu1 hgu
  rw [rpow_mul (by linarith), rpow_mul (by linarith), rpow_two, rpow_two, ← mul_pow,
    ← mul_pow] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow √A, sq_sqrt hA0]

/-- **`exp(-a (log g⁻²)^q)` decreases faster than every power of `g`** for `a > 0` and `q > 1`. -/
theorem exists_exp_neg_log_rpow_le {a q : ℝ} (ha : 0 < a) (hq : 1 < q) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 →
      exp (-(a * log (g ^ (-2 : ℤ)) ^ q)) ≤ A * (g ^ 2) ^ m := by
  -- `m y ≤ a y^q` beyond `Y = (m / a)^{1/(q-1)}`
  set Y : ℝ := (m / a) ^ (1 / (q - 1)) with hY
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨exp (m * Y), (exp_pos _).le, fun g hg hg1 ↦ ?_⟩
  have hy0 := log_zpow_neg_two_nonneg hg hg1
  have hgy : (g ^ 2) ^ m = exp (-(m * log (g ^ (-2 : ℤ)))) := by
    rw [← log_inv_sq_eq_log_zpow, log_inv, mul_neg, neg_neg, exp_nat_mul, exp_log (by positivity)]
  rw [hgy, ← exp_add, exp_le_exp]
  set y := log (g ^ (-2 : ℤ))
  rcases le_total y Y with h | h
  · have h1 : 0 ≤ a * y ^ q := by positivity
    have h2 : (m : ℝ) * y ≤ m * Y := by gcongr
    linarith
  · have h2 : (m : ℝ) * y ≤ a * y ^ q := by
      rcases hy0.eq_or_lt with h0 | h0
      · rw [← h0, zero_rpow (by linarith)]
        linarith
      · have h1 : m / a ≤ y ^ (q - 1) := by
          have := rpow_le_rpow hY0 h (sub_nonneg.2 hq.le)
          rwa [hY, ← rpow_mul (by positivity), one_div_mul_cancel (sub_pos.2 hq).ne',
            rpow_one] at this
        rw [div_le_iff₀ ha] at h1
        calc (m : ℝ) * y ≤ y ^ (q - 1) * a * y := by gcongr
          _ = a * y ^ q := by
            rw [mul_right_comm, ← rpow_add_one h0.ne', sub_add_cancel, mul_comm]
    have : 0 ≤ (m : ℝ) * Y := by positivity
    linarith

/-! ### Exponentials and sums of scales -/

/-- `a e^{-y} ≤ 2 δ⁻² a⁻¹` for `y ≥ δ a`. -/
theorem mul_exp_neg_le_inv {a y δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (h : δ * a ≤ y) :
    a * exp (-y) ≤ 2 / δ ^ 2 * a⁻¹ := by
  have h1 : (δ * a) ^ 2 / 2 ≤ exp y := by
    have := quadratic_le_exp_of_nonneg (mul_pos hδ ha).le
    have := exp_le_exp.2 h
    nlinarith [mul_pos hδ ha]
  rw [exp_neg]
  calc a * (exp y)⁻¹ ≤ a * ((δ * a) ^ 2 / 2)⁻¹ := by gcongr
    _ = 2 / δ ^ 2 * a⁻¹ := by field_simp

/-- `∑_{1 ≤ j ≤ n} L^{-(m - j)} ≤ 2` for `n ≤ m` and `L ≥ 2`. -/
theorem sum_Icc_inv_pow_sub_le {L : ℝ} (hL : 2 ≤ L) {n m : ℕ} (hn : n ≤ m) :
    ∑ j ∈ Icc 1 n, (L ^ (m - j))⁻¹ ≤ 2 := by
  have hL0 : 0 < L := by linarith
  suffices h : ∑ j ∈ Icc 1 n, (L ^ (m - j))⁻¹ ≤ 2 * (L ^ (m - n))⁻¹ by
    refine h.trans (mul_le_of_le_one_right zero_le_two ?_)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  induction n with
  | zero =>
    rw [Icc_eq_empty (by norm_num), sum_empty]
    positivity
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 := ih (by omega)
    rw [show m - n = (m - (n + 1)) + 1 by omega, pow_succ, mul_inv] at h1
    have h2 : L⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos hL
    have h3 : 0 < (L ^ (m - (n + 1)))⁻¹ := by positivity
    nlinarith

end Real
