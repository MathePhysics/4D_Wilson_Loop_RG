module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The constants of the covering bound

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`: "`m⁵e^{−δ₄m/2} ⩽ (10/(eδ₄))⁵`, `δ₄ = (4M)^{−1}`,
and `(1 − e^{−δ₄/2})^{−1} ⩽ 2/δ₄ + 1 ⩽ 9M`. Since `ℓ/(8M) = ½δ₄ℓ ⩾ ¼δ₄ℓ` and `M^{10}K² ⩽ CM⁶C₉`, the two sums give
(`eq:polarisation-covering`) with a number `C_*` which depends on `L` and `G` only."

The elementary bounds which turn the two sums of the moments into `C_*M⁶C₉E₀e^{−δ₄ℓ/(4a)}`, with
`δ₄ = ¼min{δ, M^{−1}}` (the core has `δ₆M ⩾ 1`, so that `δ₄ = (4M)^{−1}`; here `δ` is arbitrary and the constants
depend on `min{δ, 1}`):
* `two_div_one_sub_exp_le`: `2/(1 − e^{−x}) ⩽ 2 + 2/x`; `two_div_le_two_div_one_sub_exp`: `2/x ⩽ 2/(1 − e^{−x})`;
* `pow_mul_exp_neg_le`: `x^ke^{−ax} ⩽ (k/a)^k`; `min_inv_ge`: `min{δ, 1}/M ⩽ min{δ, M^{−1}}`;
* `moment_const_le` (the factors of the first sum), `lambda_ratio_le` (the counting factors of the bounds of two
  decay statements with different rates), `lambda_fibre_le` (the fibre factor, for `32M ⩽ n`), `K_ratio_le` (the
  factors `K` of two bounds with different `a₆`, `C₂₀`), `n6_exp_le` (the factor `n⁶e^{−32n/M}`). -/

open Real

noncomputable section

namespace CoreLean
namespace Cover

lemma two_div_one_sub_exp_le {x : ℝ} (hx : 0 < x) : 2 / (1 - Real.exp (-x)) ≤ 2 + 2 / x := by
  have hu : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpos : 0 < 1 - Real.exp (-x) := by linarith
  -- `(x + 1)e^{−x} ⩽ 1`
  have h1 : (x + 1) * Real.exp (-x) ≤ 1 := by
    have h := Real.add_one_le_exp x
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-x)]
  rw [div_le_iff₀ hpos]
  have e : (2 + 2 / x) * (1 - Real.exp (-x)) - 2 = 2 / x * (1 - (x + 1) * Real.exp (-x)) := by
    field_simp; ring
  have : 0 ≤ 2 / x * (1 - (x + 1) * Real.exp (-x)) := mul_nonneg (by positivity) (by linarith)
  linarith

lemma two_div_le_two_div_one_sub_exp {x : ℝ} (hx : 0 < x) : 2 / x ≤ 2 / (1 - Real.exp (-x)) := by
  have hu : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := Real.add_one_le_exp (-x)
  exact div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)

lemma pow_mul_exp_neg_le (k : ℕ) (hk : 0 < k) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ k * Real.exp (-(a * x)) ≤ ((k : ℝ) / a) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- `y ≔ ax/k` satisfies `ye^{−y} ⩽ 1`
  set y := a * x / k with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : y * Real.exp (-y) ≤ 1 := by
    have h := Real.add_one_le_exp y
    have e : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-y)]
  have h2 : x * Real.exp (-y) ≤ k / a := by
    have e : x * Real.exp (-y) = k / a * (y * Real.exp (-y)) := by rw [hy]; field_simp
    rw [e]
    calc (k : ℝ) / a * (y * Real.exp (-y)) ≤ k / a * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k / a := mul_one _
  have h0 : 0 ≤ x * Real.exp (-y) := mul_nonneg hx (Real.exp_pos _).le
  calc x ^ k * Real.exp (-(a * x)) = (x * Real.exp (-y)) ^ k := by
        rw [mul_pow, ← Real.exp_nat_mul, hy]; congr 2; field_simp
    _ ≤ ((k : ℝ) / a) ^ k := pow_le_pow_left₀ h0 h2 k

lemma min_inv_ge {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) : min δ 1 / M ≤ min δ M⁻¹ := by
  have hM0 : 0 < M := by linarith
  refine le_min ?_ ?_
  · rw [div_le_iff₀ hM0]
    calc min δ 1 ≤ δ := min_le_left _ _
      _ = δ * 1 := (mul_one _).symm
      _ ≤ δ * M := mul_le_mul_of_nonneg_left hM hδ.le
  · rw [div_le_iff₀ hM0, inv_mul_cancel₀ hM0.ne']
    exact min_le_right _ _

/-- **The factors of the first sum of the moments.** -/
lemma moment_const_le {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) :
    2 * ((8 / (min δ M⁻¹ / 4)) ^ 2 * Real.exp (-2)) * (2 / (1 - Real.exp (-(min δ M⁻¹ / 4 / 4 / 4)))) ^ 4 ≤
      2 * 32 ^ 2 * 130 ^ 4 / min δ 1 ^ 6 * M ^ 6 := by
  have hM0 : 0 < M := by linarith
  set m := min δ 1 with hm
  have hm0 : 0 < m := lt_min hδ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmin := min_inv_ge hδ hM
  rw [← hm] at hmin
  have hmM : 0 < m / M := div_pos hm0 hM0
  have hδ' : 0 < min δ M⁻¹ := lt_min hδ (inv_pos.2 hM0)
  -- `8/δ₄ ⩽ 32M/m`
  have h1 : 8 / (min δ M⁻¹ / 4) ≤ 32 * M / m := by
    calc 8 / (min δ M⁻¹ / 4) ≤ 8 / (m / M / 4) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = 32 * M / m := by field_simp; ring
  -- `2/(1 − e^{−δ₄/16}) ⩽ 130M/m`
  have h2 : 2 / (1 - Real.exp (-(min δ M⁻¹ / 4 / 4 / 4))) ≤ 130 * M / m := by
    refine (two_div_one_sub_exp_le (by positivity)).trans ?_
    have h3 : 2 / (min δ M⁻¹ / 4 / 4 / 4) ≤ 128 * M / m := by
      calc 2 / (min δ M⁻¹ / 4 / 4 / 4) ≤ 2 / (m / M / 4 / 4 / 4) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = 128 * M / m := by field_simp; ring
    have h4 : 2 ≤ 2 * M / m := by
      rw [le_div_iff₀ hm0]; nlinarith
    calc 2 + 2 / (min δ M⁻¹ / 4 / 4 / 4) ≤ 2 * M / m + 128 * M / m := add_le_add h4 h3
      _ = 130 * M / m := by ring
  have he : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  calc 2 * ((8 / (min δ M⁻¹ / 4)) ^ 2 * Real.exp (-2)) * (2 / (1 - Real.exp (-(min δ M⁻¹ / 4 / 4 / 4)))) ^ 4
      ≤ 2 * ((32 * M / m) ^ 2 * 1) * (130 * M / m) ^ 4 := by
        gcongr
        · exact (div_pos two_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by
            have : 0 < min δ M⁻¹ / 4 / 4 / 4 := by positivity
            linarith)))).le
    _ = 2 * 32 ^ 2 * 130 ^ 4 / m ^ 6 * M ^ 6 := by field_simp

/-- **The counting factors of two decay bounds with different rates.** -/
lemma lambda_ratio_le {δ δd M : ℝ} (hδ : 0 < δ) (hδd : 0 < δd) (hM : 1 ≤ M) :
    (2 / (1 - Real.exp (-(min δd M⁻¹ / 2 / 4)))) ^ 4 ≤
      (9 / (8 * min δd 1)) ^ 4 * (2 / (1 - Real.exp (-(min δ M⁻¹ / 2 / 4)))) ^ 4 := by
  have hM0 : 0 < M := by linarith
  set md := min δd 1 with hmd
  have hmd0 : 0 < md := lt_min hδd one_pos
  have hmd1 : md ≤ 1 := min_le_right _ _
  have hmin := min_inv_ge hδd hM
  rw [← hmd] at hmin
  have hδ' : 0 < min δ M⁻¹ := lt_min hδ (inv_pos.2 hM0)
  have hδd' : 0 < min δd M⁻¹ := lt_min hδd (inv_pos.2 hM0)
  -- the factor with the rate `δd` is at most `18M/md`
  have h1 : 2 / (1 - Real.exp (-(min δd M⁻¹ / 2 / 4))) ≤ 18 * M / md := by
    refine (two_div_one_sub_exp_le (by positivity)).trans ?_
    have h3 : 2 / (min δd M⁻¹ / 2 / 4) ≤ 16 * M / md := by
      calc 2 / (min δd M⁻¹ / 2 / 4) ≤ 2 / (md / M / 2 / 4) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = 16 * M / md := by field_simp; ring
    have h4 : 2 ≤ 2 * M / md := by
      rw [le_div_iff₀ hmd0]; nlinarith
    calc 2 + 2 / (min δd M⁻¹ / 2 / 4) ≤ 2 * M / md + 16 * M / md := add_le_add h4 h3
      _ = 18 * M / md := by ring
  -- the factor with the rate `δ` is at least `16M`
  have h2 : 16 * M ≤ 2 / (1 - Real.exp (-(min δ M⁻¹ / 2 / 4))) := by
    refine le_trans ?_ (two_div_le_two_div_one_sub_exp (by positivity))
    have : min δ M⁻¹ / 2 / 4 ≤ M⁻¹ / 8 := by have := min_le_right δ M⁻¹; linarith
    calc 16 * M = 2 / (M⁻¹ / 8) := by field_simp; ring
      _ ≤ 2 / (min δ M⁻¹ / 2 / 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) this
  have h0 : 0 ≤ 2 / (1 - Real.exp (-(min δd M⁻¹ / 2 / 4))) :=
    (div_pos two_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by
      have : 0 < min δd M⁻¹ / 2 / 4 := by positivity
      linarith)))).le
  rw [← mul_pow]
  refine pow_le_pow_left₀ h0 ?_ 4
  calc 2 / (1 - Real.exp (-(min δd M⁻¹ / 2 / 4))) ≤ 18 * M / md := h1
    _ = 9 / (8 * md) * (16 * M) := by field_simp; ring
    _ ≤ 9 / (8 * md) * (2 / (1 - Real.exp (-(min δ M⁻¹ / 2 / 4)))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The fibre factor** for `32M ⩽ n`. -/
lemma lambda_fibre_le {δd M n : ℝ} (hδd : 0 < δd) (hM : 1 ≤ M) (hn : 32 * M ≤ n) :
    (2 / (1 - Real.exp (-(min δd M⁻¹ / 4 * n / 8)))) ^ 4 ≤ (2 / (1 - Real.exp (-min δd 1))) ^ 4 := by
  have hM0 : 0 < M := by linarith
  have hmin := min_inv_ge hδd hM
  have hmd0 : 0 < min δd 1 := lt_min hδd one_pos
  have hx : min δd 1 ≤ min δd M⁻¹ / 4 * n / 8 := by
    have h1 : min δd 1 = min δd 1 / M / 4 * (32 * M) / 8 := by field_simp; ring
    rw [h1]
    gcongr
  have hpos : 0 < 1 - Real.exp (-min δd 1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hle : 1 - Real.exp (-min δd 1) ≤ 1 - Real.exp (-(min δd M⁻¹ / 4 * n / 8)) := by
    have := Real.exp_le_exp.2 (neg_le_neg hx); linarith
  have h0 : 0 ≤ 2 / (1 - Real.exp (-(min δd M⁻¹ / 4 * n / 8))) := div_nonneg zero_le_two (by linarith)
  exact pow_le_pow_left₀ h0 (div_le_div_of_nonneg_left zero_le_two hpos hle) 4

/-- **The factors `K` of two bounds with different `a₆` and `C₂₀`.** -/
lemma K_ratio_le {α₀ α₁ a₆ a₆d C₂₀ C₂₀d : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (ha₆ : 0 < a₆) (ha₆d : 0 < a₆d)
    (hC : 0 < C₂₀) (hCd : 0 < C₂₀d) :
    C₂₀d / min (min α₀ a₆d) (min α₁ a₆d) ≤
      C₂₀d / C₂₀ * max 1 (a₆ / a₆d) * (C₂₀ / min (min α₀ a₆) (min α₁ a₆)) := by
  have e1 : min (min α₀ a₆d) (min α₁ a₆d) = min (min α₀ α₁) a₆d := by
    rw [min_min_min_comm, min_self]
  have e2 : min (min α₀ a₆) (min α₁ a₆) = min (min α₀ α₁) a₆ := by
    rw [min_min_min_comm, min_self]
  rw [e1, e2]
  set μ := min α₀ α₁
  have hμ : 0 < μ := lt_min hα₀ hα₁
  have hd : 0 < min μ a₆d := lt_min hμ ha₆d
  have hp : 0 < min μ a₆ := lt_min hμ ha₆
  have hr : 1 ≤ max 1 (a₆ / a₆d) := le_max_left _ _
  -- `min{μ, a₆} ⩽ max{1, a₆/a₆d}min{μ, a₆d}`
  have hkey : min μ a₆ ≤ max 1 (a₆ / a₆d) * min μ a₆d := by
    rcases le_total μ a₆d with h | h
    · rw [min_eq_left h]
      calc min μ a₆ ≤ μ := min_le_left _ _
        _ = 1 * μ := (one_mul _).symm
        _ ≤ max 1 (a₆ / a₆d) * μ := mul_le_mul_of_nonneg_right hr hμ.le
    · rw [min_eq_right h]
      calc min μ a₆ ≤ a₆ := min_le_right _ _
        _ = a₆ / a₆d * a₆d := by field_simp
        _ ≤ max 1 (a₆ / a₆d) * a₆d := mul_le_mul_of_nonneg_right (le_max_right _ _) ha₆d.le
  rw [show C₂₀d / C₂₀ * max 1 (a₆ / a₆d) * (C₂₀ / min μ a₆) = C₂₀d * max 1 (a₆ / a₆d) / min μ a₆ by
    field_simp]
  rw [div_le_div_iff₀ hd hp]
  calc C₂₀d * min μ a₆ ≤ C₂₀d * (max 1 (a₆ / a₆d) * min μ a₆d) := mul_le_mul_of_nonneg_left hkey hCd.le
    _ = C₂₀d * max 1 (a₆ / a₆d) * min μ a₆d := by ring

/-- **The factor `n⁶e^{−32n/M}`.** -/
lemma n6_exp_le {δ M n : ℝ} (hM : 1 ≤ M) (hn : 0 ≤ n) :
    n ^ 6 * Real.exp (-(32 * n / M)) ≤ (6 / 31) ^ 6 * M ^ 6 * Real.exp (-(min δ M⁻¹ / 4 * n / 4)) := by
  have hM0 : 0 < M := by linarith
  have h1 := pow_mul_exp_neg_le 6 (by norm_num) (a := 31 / M) (by positivity) hn
  have e : Real.exp (-(32 * n / M)) = Real.exp (-(31 / M * n)) * Real.exp (-(n / M)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h2 : Real.exp (-(n / M)) ≤ Real.exp (-(min δ M⁻¹ / 4 * n / 4)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : min δ M⁻¹ ≤ M⁻¹ := min_le_right _ _
    calc min δ M⁻¹ / 4 * n / 4 ≤ M⁻¹ / 4 * n / 4 := by gcongr
      _ ≤ n / M := by rw [div_eq_mul_inv n M]; nlinarith [inv_pos.2 hM0]
  calc n ^ 6 * Real.exp (-(32 * n / M)) = n ^ 6 * Real.exp (-(31 / M * n)) * Real.exp (-(n / M)) := by
        rw [e]; ring
    _ ≤ ((6 : ℕ) / (31 / M)) ^ 6 * Real.exp (-(min δ M⁻¹ / 4 * n / 4)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (6 / 31) ^ 6 * M ^ 6 * Real.exp (-(min δ M⁻¹ / 4 * n / 4)) := by
        push_cast; field_simp

end Cover
end CoreLean

end
