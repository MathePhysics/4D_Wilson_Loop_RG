module

public import CoreLean.WilsonLoop.Core.BlockSizeGrowth
public import CoreLean.WilsonLoop.Proof.InductiveStepConditions

/-!
# An affine word rate and the least block exponent — [WL] `app:conditions`

Stage 3 chooses the rate of the words in terms of the rate of the terms before choosing
the block size. The same rule must work as the term rate increases.

## Main statements

* `CoreLean.WilsonLoop.exists_affine_wordRate` gives one affine rule `κ₁ = a + s κ` satisfying
  the four counts and the lower bounds `1` and `2¹⁰ κ`. The intercept can be taken above
  any prescribed bound (`exists_affine_wordRate_ge`).
* `BlockSizeData.exists_mStar_affine_le` bounds the exponent of the least block size
  along any such rule by a multiple of `1 + log κ`, as required in `WLThresholds.exists_m_le`.
* `BlockSizeData.isBlockSize_pow_of_mStar_le` gives a block size at every larger exponent.

## Implementation notes

Start with the counts at the least admissible term rate. The slope of the marked-size
constant makes the component rate independent of the term rate. For the block exponent
take logarithms in the linear bound on the least power of `L`.

## References

* [WL] `app:conditions`, stage 3, `eq:count-conditions`, `eq:marked-size-constants`.
* Core `def:block-size`, `eq:block-size`.
-/

public section

namespace CoreLean.WilsonLoop

open Filter

variable {L : ℕ} {ν Λ κ κ' κ₁ κ₁' : ℝ}

/-- [WL] `eq:count-conditions` persists when both the term rate and the component rate
increase. The word rate enters the conditions only through the latter. -/
theorem CountConditions.mono (h : CountConditions ν Λ L κ κ₁) (hκ : κ ≤ κ')
    (hr : componentRate L κ κ₁ ≤ componentRate L κ' κ₁') :
    CountConditions ν Λ L κ' κ₁' := by
  refine ⟨h.ν_le, h.le_L, h.ten_le_markedPolymerRate.trans ?_, le_trans ?_ h.pow_mul_exp_le⟩
  · unfold markedPolymerRate
    exact div_le_div_of_nonneg_right hκ (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hr)) (by positivity)

/-- At a fixed term rate one may increase the word rate in [WL] `eq:count-conditions`. -/
theorem CountConditions.mono_right (h : CountConditions ν Λ L κ κ₁) (h₁ : κ₁ ≤ κ₁') :
    CountConditions ν Λ L κ κ₁' := by
  apply h.mono le_rfl
  unfold componentRate
  gcongr

/-- [WL] `app:conditions`, stage 3. An affine word rate with intercept at least `a₀`
suffices for `eq:count-conditions` and both lower bounds at every term rate allowed by
`lem:group-weight`. The proof takes the coefficient of `κ` in `eq:marked-size-constants`
as the slope. -/
theorem exists_affine_wordRate_ge (hΛ : 0 < Λ) (hν : 0 < ν)
    (hν' : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : blockingThreshold Λ ≤ L) (a₀ : ℝ) :
    ∃ a s : ℝ, a₀ ≤ a ∧ 0 ≤ a ∧ 0 ≤ s ∧ ∀ κ : ℝ, 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ →
      1 ≤ a + s * κ ∧ 2 ^ 10 * κ ≤ a + s * κ ∧ CountConditions ν Λ L κ (a + s * κ) := by
  let κ₀ : ℝ := 2 ^ 9 * (2 + 16 * Real.log 2)
  let s : ℝ := 194481 / 4 + 15
  have hκ₀ : 0 ≤ κ₀ := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    unfold κ₀
    positivity
  have hs : 2 ^ 10 ≤ s := by norm_num [s]
  have hs₀ : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 2 ^ 10).trans hs
  obtain ⟨a, hc, ha₀, ha⟩ := ((eventually_countConditions hΛ hν hν' hL (le_refl κ₀)).and
    ((eventually_ge_atTop a₀).and (eventually_ge_atTop (1 : ℝ)))).exists
  have ha_nonneg := zero_le_one.trans ha
  have hc₀ := hc.mono_right (le_add_of_nonneg_right (mul_nonneg hs₀ hκ₀))
  refine ⟨a, s, ha₀, ha_nonneg, hs₀, fun κ hκ ↦ ?_⟩
  have hκ_nonneg := hκ₀.trans hκ
  refine ⟨le_add_of_le_of_nonneg ha (mul_nonneg hs₀ hκ_nonneg),
    (mul_le_mul_of_nonneg_right hs hκ_nonneg).trans (le_add_of_nonneg_left ha_nonneg),
    hc₀.mono hκ ?_⟩
  -- The slope cancels the entire term-rate dependence of the component rate.
  unfold componentRate markedSizeConstant s
  exact le_of_eq (by ring)

/-- [WL] `app:conditions`, stage 3. Choose the word rate once as an affine function of
the term rate, with the counts of `eq:count-conditions` and `κ₁ ≥ max 1 (2¹⁰ κ)`. -/
theorem exists_affine_wordRate (hΛ : 0 < Λ) (hν : 0 < ν)
    (hν' : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : blockingThreshold Λ ≤ L) :
    ∃ a s : ℝ, 0 ≤ a ∧ 0 ≤ s ∧ ∀ κ : ℝ, 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ →
      1 ≤ a + s * κ ∧ 2 ^ 10 * κ ≤ a + s * κ ∧ CountConditions ν Λ L κ (a + s * κ) := by
  obtain ⟨a, s, _, h⟩ := exists_affine_wordRate_ge hΛ hν hν' hL 0
  exact ⟨a, s, h⟩

end CoreLean.WilsonLoop

namespace CoreLean.RetainedSmallField.BlockSizeData

variable (D : BlockSizeData)

/-- Core `def:block-size`. Any exponent at least the least admissible one gives a block size. -/
theorem isBlockSize_pow_of_mStar_le {κ₁ : ℝ} {m : ℕ} (hm : D.mStar κ₁ ≤ m) :
    D.IsBlockSize κ₁ (D.L ^ m) := by
  have hL : 0 < D.L := (by norm_num : 0 < 3).trans_le D.three_le_L
  exact ⟨⟨m, rfl⟩, Nat.pow_le_pow_right hL hm⟩

/-- Along an affine word rate with nonnegative coefficients, the least block size of
Core `def:block-size` is bounded by a constant times the term rate for `κ ≥ 1`
([WL] `app:conditions`, stage 3). -/
theorem exists_Mstar_affine_le_mul (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ κ : ℝ, 1 ≤ κ → (D.Mstar (a + s * κ) : ℝ) ≤ B * κ := by
  have hδ := D.rates.δM_pos
  have hL : (1 : ℝ) ≤ D.L := by
    exact_mod_cast (by norm_num : 1 ≤ 3).trans D.three_le_L
  let T := max 1 (D.threshold 0)
  have hT : 1 ≤ T := le_max_left _ _
  refine ⟨D.L * (T + 2 ^ 14 * (a + s) / D.rates.δM),
    one_le_mul_of_one_le_of_one_le hL (le_add_of_le_of_nonneg hT (by positivity)), ?_⟩
  intro κ hκ
  have hκ₀ := zero_le_one.trans hκ
  refine (D.Mstar_le_affine (show 0 ≤ a + s * κ by positivity)).trans ?_
  -- Absorb each constant term using `T ≤ T κ` and `a ≤ a κ`.
  rw [mul_assoc, add_mul, div_mul_eq_mul_div, mul_assoc, add_mul]
  have hTκ := le_mul_of_one_le_right (zero_le_one.trans hT) hκ
  have haκ := le_mul_of_one_le_right ha hκ
  gcongr

/-- The least exponent of Core `def:block-size` along an affine word rate with nonnegative
coefficients satisfies the logarithmic bound of `WLThresholds.exists_m_le` for `κ ≥ 1`
([WL] `app:conditions`, stage 3). -/
theorem exists_mStar_affine_le (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ∃ c : ℝ, ∀ κ : ℝ, 1 ≤ κ → (D.mStar (a + s * κ) : ℝ) ≤ c * (1 + Real.log κ) := by
  obtain ⟨B, hB, hM⟩ := D.exists_Mstar_affine_le_mul a s ha hs
  have hL : (1 : ℝ) < D.L := by
    exact_mod_cast (by norm_num : 1 < 3).trans_le D.three_le_L
  refine ⟨(Real.log B + 1) / Real.log D.L, fun κ hκ ↦ ?_⟩
  have hpow : (D.L : ℝ) ^ D.mStar (a + s * κ) ≤ B * κ := by
    simpa only [Mstar, Nat.cast_pow] using hM κ hκ
  have h := Real.log_le_log (pow_pos (zero_lt_one.trans hL) _) hpow
  rw [Real.log_pow, Real.log_mul (zero_lt_one.trans_le hB).ne' (zero_lt_one.trans_le hκ).ne'] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos hL)]
  exact h.trans (by linarith only [mul_nonneg (Real.log_nonneg hB) (Real.log_nonneg hκ)])

end CoreLean.RetainedSmallField.BlockSizeData
