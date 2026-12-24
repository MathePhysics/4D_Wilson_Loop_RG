module

public import CoreLean.NearDataSecond
public import CoreLean.CubeSmallField

@[expose] public section

/-! # `lem:near-data-differences`: the second differences of `Ψ`

Proof of `lem:near-data-differences`, "The field": "The function `Ψ` is holomorphic with bounded derivatives on the
ball of the radius `1/32`, and the first differences of `Ψ(a₀𝐀, a₀𝔥)` at a site are sums of the first differences of
the two arguments multiplied by derivatives of `Ψ`, which are Lipschitz continuous; so `A` satisfies the same three
bounds with another constant `C`."

The Hölder bound of the differences of `A` is used in the lemma only for the pairs `(x, x + e)`; there it is the second
difference of `Ψ` at the four points `w(x), w(x + e'), w(x + e), w(x + e + e')`, `w = (a₀𝐀, a₀𝔥)`. `Ψ` is holomorphic on
`‖w₁‖ + ‖w₂‖ < log 2` (`analyticOnNhd_psi`) and bounded by `10/32` on the ball of the radius `1/32` (`norm_psi_le9`);
Cauchy's estimate gives `‖DΨ‖ ⩽ 20` on the ball of the radius `1/64` and `‖D²Ψ‖ ⩽ 2560` on that of `1/128`
(`norm_fderiv_le`, `norm_fderiv2_le`), and `second_diff_le` gives `psi_second_diff`:
`‖Ψ(w₄) − Ψ(w₂) − Ψ(w₃) + Ψ(w₁)‖ ⩽ 2560 max(‖w₂ − w₁‖, ‖w₄ − w₃‖)‖w₄ − w₂‖ + 20‖w₄ − w₂ − w₃ + w₁‖`.
For the field `A = a₀^{−1}Ψ(a₀𝐀, a₀𝔥)` (`nearA_eq_psi`) at four pairs `wᵢ = (𝐀ᵢ, 𝔥ᵢ)` with `a₀‖wᵢ‖ ⩽ 1/128`:
`‖A₄ − A₂ − A₃ + A₁‖ ⩽ 2560a₀ max(‖w₂ − w₁‖, ‖w₄ − w₃‖)‖w₄ − w₂‖ + 20‖w₄ − w₂ − w₃ + w₁‖` (`psi_scaled_second_diff`). -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace NearDataPsi

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `Ψ` as a function of the pair. -/
def psiP (w : Mat × Mat) : Mat := psi w.1 w.2

theorem psiP_analyticOnNhd : AnalyticOnNhd ℂ (psiP (N := N)) (ball 0 (1 / 32)) := fun w hw => by
  rw [mem_ball, dist_zero_right] at hw
  have h1 : ‖w.1‖ < 1 / 32 := (norm_fst_le w).trans_lt hw
  have h2 : ‖w.2‖ < 1 / 32 := (norm_snd_le w).trans_lt hw
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  exact analyticOnNhd_psi w (show ‖w.1‖ + ‖w.2‖ < Real.log 2 by linarith only [h1, h2, hlog])

theorem psiP_bound : ∀ w ∈ ball (0 : Mat × Mat) (1 / 32), ‖psiP w‖ ≤ 10 / 32 := fun w hw => by
  rw [mem_ball, dist_zero_right] at hw
  have h1 : ‖w.1‖ < 1 / 32 := (norm_fst_le w).trans_lt hw
  have h2 : ‖w.2‖ < 1 / 32 := (norm_snd_le w).trans_lt hw
  have := CubeSmallField.norm_psi_le9 h1.le h2.le
  unfold psiP
  linarith only [this, h1, h2]

/-- **The second difference of `Ψ`** (see the module documentation). -/
theorem psi_second_diff {w₁ w₂ w₃ w₄ : Mat × Mat} (h₁ : ‖w₁‖ ≤ 1 / 128) (h₂ : ‖w₂‖ ≤ 1 / 128)
    (h₃ : ‖w₃‖ ≤ 1 / 128) (h₄ : ‖w₄‖ ≤ 1 / 128) :
    ‖psiP w₄ - psiP w₂ - psiP w₃ + psiP w₁‖ ≤
      2560 * max ‖w₂ - w₁‖ ‖w₄ - w₃‖ * ‖w₄ - w₂‖ + 20 * ‖w₄ - w₂ - w₃ + w₁‖ := by
  have ha := psiP_analyticOnNhd (N := N)
  have hD : Convex ℝ (closedBall (0 : Mat × Mat) (1 / 128)) := convex_closedBall _ _
  have hin : ∀ x ∈ closedBall (0 : Mat × Mat) (1 / 128), x ∈ ball (0 : Mat × Mat) (1 / 32) := fun x hx => by
    rw [mem_closedBall, dist_zero_right] at hx
    rw [mem_ball, dist_zero_right]; linarith only [hx]
  have hnorm : ∀ x ∈ closedBall (0 : Mat × Mat) (1 / 128), ‖x‖ ≤ 1 / 128 := fun x hx => by
    rwa [mem_closedBall, dist_zero_right] at hx
  have hF : ∀ x ∈ closedBall (0 : Mat × Mat) (1 / 128), DifferentiableAt ℂ psiP x := fun x hx =>
    (ha x (hin x hx)).differentiableAt
  have hF' : ∀ x ∈ closedBall (0 : Mat × Mat) (1 / 128), DifferentiableAt ℂ (fderiv ℂ psiP) x := fun x hx =>
    (ha.fderiv x (hin x hx)).differentiableAt
  have hK₁ : ∀ x ∈ closedBall (0 : Mat × Mat) (1 / 128), ‖fderiv ℂ psiP x‖ ≤ 20 := fun x hx => by
    have := CauchyBanach.norm_fderiv_le (by norm_num : (0 : ℝ) < 1 / 32) ha.differentiableOn psiP_bound
      (show ‖x‖ ≤ 1 / 32 / 2 by linarith only [hnorm x hx])
    calc ‖fderiv ℂ psiP x‖ ≤ 2 * (10 / 32) / (1 / 32) := this
      _ = 20 := by norm_num
  have hK₂ : ∀ x ∈ closedBall (0 : Mat × Mat) (1 / 128), ‖fderiv ℂ (fderiv ℂ psiP) x‖ ≤ 2560 := fun x hx => by
    have := CauchyBanach.norm_fderiv2_le (by norm_num : (0 : ℝ) < 1 / 32) ha psiP_bound
      (show ‖x‖ ≤ 1 / 32 / 4 by linarith only [hnorm x hx])
    calc ‖fderiv ℂ (fderiv ℂ psiP) x‖ ≤ 8 * (10 / 32) / (1 / 32) ^ 2 := this
      _ = 2560 := by norm_num
  have hm : ∀ w : Mat × Mat, ‖w‖ ≤ 1 / 128 → w ∈ closedBall (0 : Mat × Mat) (1 / 128) := fun w hw => by
    rwa [mem_closedBall, dist_zero_right]
  exact CauchyBanach.second_diff_le hD hF hF' hK₁ hK₂ (hm _ h₁) (hm _ h₂) (hm _ h₃) (hm _ h₄)

/-- **The second difference of `a^{−1}Ψ(a·)`** (see the module documentation), for `a > 0` and `a‖wᵢ‖ ⩽ 1/128`. -/
theorem psi_scaled_second_diff {a : ℝ} (ha : 0 < a) {w₁ w₂ w₃ w₄ : Mat × Mat} (h₁ : a * ‖w₁‖ ≤ 1 / 128)
    (h₂ : a * ‖w₂‖ ≤ 1 / 128) (h₃ : a * ‖w₃‖ ≤ 1 / 128) (h₄ : a * ‖w₄‖ ≤ 1 / 128) :
    ‖((a : ℂ))⁻¹ • (psiP ((a : ℂ) • w₄) - psiP ((a : ℂ) • w₂) - psiP ((a : ℂ) • w₃) + psiP ((a : ℂ) • w₁))‖ ≤
      2560 * a * max ‖w₂ - w₁‖ ‖w₄ - w₃‖ * ‖w₄ - w₂‖ + 20 * ‖w₄ - w₂ - w₃ + w₁‖ := by
  have hn : ∀ w : Mat × Mat, ‖(a : ℂ) • w‖ = a * ‖w‖ := fun w => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have key := psi_second_diff (N := N) (w₁ := (a : ℂ) • w₁) (w₂ := (a : ℂ) • w₂) (w₃ := (a : ℂ) • w₃)
    (w₄ := (a : ℂ) • w₄) (by rw [hn]; exact h₁) (by rw [hn]; exact h₂) (by rw [hn]; exact h₃) (by rw [hn]; exact h₄)
  have e1 : (a : ℂ) • w₂ - (a : ℂ) • w₁ = (a : ℂ) • (w₂ - w₁) := (smul_sub _ _ _).symm
  have e2 : (a : ℂ) • w₄ - (a : ℂ) • w₃ = (a : ℂ) • (w₄ - w₃) := (smul_sub _ _ _).symm
  have e3 : (a : ℂ) • w₄ - (a : ℂ) • w₂ = (a : ℂ) • (w₄ - w₂) := (smul_sub _ _ _).symm
  have e4 : (a : ℂ) • w₄ - (a : ℂ) • w₂ - (a : ℂ) • w₃ + (a : ℂ) • w₁ = (a : ℂ) • (w₄ - w₂ - w₃ + w₁) := by
    simp only [smul_sub, smul_add]
  rw [e1, e2, e4, e3, hn, hn, hn, hn] at key
  have hmax : max (a * ‖w₂ - w₁‖) (a * ‖w₄ - w₃‖) = a * max ‖w₂ - w₁‖ ‖w₄ - w₃‖ :=
    (mul_max_of_nonneg _ _ ha.le).symm
  rw [hmax] at key
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc a⁻¹ * ‖psiP ((a : ℂ) • w₄) - psiP ((a : ℂ) • w₂) - psiP ((a : ℂ) • w₃) + psiP ((a : ℂ) • w₁)‖
      ≤ a⁻¹ * (2560 * (a * max ‖w₂ - w₁‖ ‖w₄ - w₃‖) * (a * ‖w₄ - w₂‖) + 20 * (a * ‖w₄ - w₂ - w₃ + w₁‖)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 ha.le)
    _ = 2560 * a * max ‖w₂ - w₁‖ ‖w₄ - w₃‖ * ‖w₄ - w₂‖ + 20 * ‖w₄ - w₂ - w₃ + w₁‖ := by
        field_simp

end NearDataPsi
end CoreLean

end
