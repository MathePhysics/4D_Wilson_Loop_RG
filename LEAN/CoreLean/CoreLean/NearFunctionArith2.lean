module

public import CoreLean.NearFunctionArith

@[expose] public section

/-! # The size of `C₉` and of the coefficient `β`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`: "the rate of Proposition `prop:polarisation` is
`δ₄ = ¼min{δ₆, M^{−1}}` … and by its proof `C₉ = C(M + 1)⁴K₀²`. Hence `|β(𝐄)| ⩽ … ⩽ CM^{10}K₀²E₀`, and the same bound,
with a larger `C`, holds for `|β_j|`".

With `b = 1 + 1/δ_p`, `min{δ_p, M^{−1}} ⩾ 1/(bM)` (`min_inv_ge`), so that the factors `2/(1 − e^{−x})` of
`prop:polarisation` are at most a multiple of `M` (`two_div_le_lin`):
* `C9_le`: `C₉ ⩽ C_tK_p²e^{3/2}B_d((2 + 16b)M)⁴E₀`;
* `beta_le_poly`: `|β| ⩽ C₉M⁶(C_* + (16b)²(2 + 64b)⁴)` from `|β − β(Π)| ⩽ C_*M⁶C₉` and the bound of `β(Π)` of
  `polBeta_le` at the rate `ρ = ¼min{δ_p, M^{−1}}`. -/


noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- `min{δ_p, M^{−1}} ⩾ 1/((1 + 1/δ_p)M)`. -/
lemma min_inv_ge {δp M : ℝ} (hδp : 0 < δp) (hM : 1 ≤ M) : 1 / ((1 + 1 / δp) * M) ≤ min δp M⁻¹ := by
  have hM0 : 0 < M := by linarith
  have hb : 0 < 1 + 1 / δp := by positivity
  refine le_min ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    have : δp * ((1 + 1 / δp) * M) = (δp + 1) * M := by field_simp
    rw [this]; nlinarith
  · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hM0]
    have : 1 ≤ 1 + 1 / δp := by have := one_div_pos.2 hδp; linarith
    nlinarith

/-- **`C₉ ⩽ C_tK_p²e^{3/2}B_d((2 + 16b)M)⁴E₀`.** -/
lemma C9_le {Ct Kp E₀ δp M Bd : ℝ} (hCt : 0 ≤ Ct) (hE₀ : 0 ≤ E₀) (hBd : 0 ≤ Bd) (hδp : 0 < δp) (hM : 1 ≤ M) :
    Ct * (Kp ^ 2 * Real.exp (3 / 2) * Bd * (2 / (1 - Real.exp (-(min δp M⁻¹ / 2 / 4)))) ^ 4 * E₀) ≤
      Ct * (Kp ^ 2 * Real.exp (3 / 2) * Bd * ((2 + 2 * (8 * (1 + 1 / δp))) * M) ^ 4 * E₀) := by
  have hb : 0 < 1 + 1 / δp := by positivity
  have hx : 1 / ((8 * (1 + 1 / δp)) * M) ≤ min δp M⁻¹ / 2 / 4 := by
    have := min_inv_ge hδp hM
    have e : 1 / ((8 * (1 + 1 / δp)) * M) = 1 / ((1 + 1 / δp) * M) / 2 / 4 := by field_simp; ring
    rw [e]; linarith
  have hΛ := two_div_le_lin (B := 8 * (1 + 1 / δp)) (by positivity) hM hx
  have hΛ0 : 0 ≤ 2 / (1 - Real.exp (-(min δp M⁻¹ / 2 / 4))) := by
    have := Cover.two_div_le_two_div_one_sub_exp (x := min δp M⁻¹ / 2 / 4)
      (lt_of_lt_of_le (by positivity) hx)
    exact le_trans (by positivity) this
  gcongr

/-- **`|β| ⩽ C₉M⁶(C_* + (16b)²(2 + 64b)⁴)`.** -/
lemma beta_le_poly {β : ℝ} {pb : ℂ} {C9 Cs δp M e₁ : ℝ} (hC9 : 0 ≤ C9) (hCs : 0 ≤ Cs) (hδp : 0 < δp) (hM : 1 ≤ M)
    (he₁ : e₁ ≤ 1) (hβ : ‖(β : ℂ) - pb‖ ≤ Cs * M ^ 6 * C9 * e₁)
    (hpb : ‖pb‖ ≤ C9 * (4 / (min δp M⁻¹ / 4)) ^ 2 * (2 / (1 - Real.exp (-(min δp M⁻¹ / 4 / 2 / 4)))) ^ 4) :
    |β| ≤ C9 * M ^ 6 * (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) := by
  have hM0 : 0 < M := by linarith
  have hb : 0 < 1 + 1 / δp := by positivity
  have hmin := min_inv_ge hδp hM
  have hmin0 : 0 < min δp M⁻¹ := lt_of_lt_of_le (by positivity) hmin
  have h4 : 4 / (min δp M⁻¹ / 4) ≤ 16 * (1 + 1 / δp) * M := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + 1 / δp) * M)).1 hmin
    nlinarith
  have hx : 1 / ((32 * (1 + 1 / δp)) * M) ≤ min δp M⁻¹ / 4 / 2 / 4 := by
    have e : 1 / ((32 * (1 + 1 / δp)) * M) = 1 / ((1 + 1 / δp) * M) / 4 / 2 / 4 := by field_simp; ring
    rw [e]; linarith
  have hΛ := two_div_le_lin (B := 32 * (1 + 1 / δp)) (by positivity) hM hx
  have hΛ0 : 0 ≤ 2 / (1 - Real.exp (-(min δp M⁻¹ / 4 / 2 / 4))) :=
    le_trans (by positivity) (Cover.two_div_le_two_div_one_sub_exp (lt_of_lt_of_le (by positivity) hx))
  have hpb' : ‖pb‖ ≤ C9 * (16 * (1 + 1 / δp) * M) ^ 2 * ((2 + 2 * (32 * (1 + 1 / δp))) * M) ^ 4 := by
    refine hpb.trans ?_
    gcongr
  have hβabs : |β| ≤ ‖(β : ℂ) - pb‖ + ‖pb‖ := by
    have := norm_add_le ((β : ℂ) - pb) pb
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have hM6 : 1 ≤ M ^ 6 := one_le_pow₀ hM
  have h1 : Cs * M ^ 6 * C9 * e₁ ≤ Cs * M ^ 6 * C9 := by
    have : 0 ≤ Cs * M ^ 6 * C9 := by positivity
    have he0 : e₁ ≤ 1 := he₁
    nlinarith [mul_le_mul_of_nonneg_left he₁ this]
  have e2 : C9 * (16 * (1 + 1 / δp) * M) ^ 2 * ((2 + 2 * (32 * (1 + 1 / δp))) * M) ^ 4 =
      C9 * M ^ 6 * ((16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) := by ring
  rw [e2] at hpb'
  have := hβabs.trans (add_le_add (hβ.trans h1) hpb')
  linarith

end RetainedSmallField
end CoreLean

end
