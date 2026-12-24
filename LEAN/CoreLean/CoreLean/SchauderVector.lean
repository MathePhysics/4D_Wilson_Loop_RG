/-
`cor:schauder-vector` of BALABAN_CORE.tex, the steps of its proof beyond the interior estimate
(`schauder_vector_component`):

* `four_exp_first`: `‖e^{iY₁}e^{iY₂}e^{iY₃}e^{iY₄} - (I + iS)‖ ≤ e^s - 1 - s` ("a product of four exponentials `e^{iY_k}`
  differs from `id + iΣ_kY_k` by at most `e^s - 1 - s ≤ s²`"), from `eq:four-exponentials` and
  `‖S² + C‖ ≤ s²`;
* `plaquette_gauge`: in the gauge of the cube, `‖𝐔(∂p) - id‖ ≤ (a₀/a)²(2c' + 16c'²) ≤ 3c'(a₀/a)²` for `c' ≤ 1/32`, from
  `‖S‖ ≤ 2c'(a₀/a)²` (two differences of `𝐚`) and `s ≤ 4c'(a₀/a) ≤ 1`;
* `rho_vec_bound`: with `‖v‖ ≤ Waθ'Λ`, the four terms of `ρ` (`K(𝐔)` and `Δ'(𝐔)` at most `⅛(C₈ + C_Δ)a^{-2}‖v‖`, the
  projection term at most `LC_Pe^{¼δ₀D_L}a^{-1}θ'Λ`, the constraint term at most `q_QL²a^{-2}‖v‖`) are at most
  `W₂a^{-1}θ'Λ`, `W₂ = W(1 + ⅛(C₈ + C_Δ) + q_QL²) + LC_Pe^{¼δ₀D_L}`;
* `lambda0_bound`: the modulus of `J_μ` in the units of `a`: `Λ₀ = 3LΛ` (`L‖J‖_β(|z|₁/a)^β` near the diagonal, `3L‖J‖_∞(|z|₁/a)^β`
  away from it);
* `schauder_vector_constant`: `C_I(β)(V + Λ₀)` with `V = W₂θ'Λ`, `Λ₀ ≤ 3LW₂θ'Λ`, and the multiplication by `ζ` give
  `B'_S(β, q_Q) = (C_I(β)(1 + 3L) + 2)W₂`.
-/
module

public import CoreLean.ProductExp
public import CoreLean.SchauderInput

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace InteriorSchauder

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `‖S² + C‖ ≤ s²` with `S = ΣY_k`, `C = Σ_{k<l}[Y_k, Y_l]`, `s = Σ‖Y_k‖`. -/
lemma norm_quad_le (Y₁ Y₂ Y₃ Y₄ : Mat) :
    ‖(Y₁ + Y₂ + Y₃ + Y₄) ^ 2 + ((Y₁ * Y₂ - Y₂ * Y₁) + (Y₁ * Y₃ - Y₃ * Y₁) + (Y₁ * Y₄ - Y₄ * Y₁) +
      (Y₂ * Y₃ - Y₃ * Y₂) + (Y₂ * Y₄ - Y₄ * Y₂) + (Y₃ * Y₄ - Y₄ * Y₃))‖ ≤ (‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖) ^ 2 := by
  have e : (Y₁ + Y₂ + Y₃ + Y₄) ^ 2 + ((Y₁ * Y₂ - Y₂ * Y₁) + (Y₁ * Y₃ - Y₃ * Y₁) + (Y₁ * Y₄ - Y₄ * Y₁) +
      (Y₂ * Y₃ - Y₃ * Y₂) + (Y₂ * Y₄ - Y₄ * Y₂) + (Y₃ * Y₄ - Y₄ * Y₃)) =
      Y₁ * Y₁ + Y₂ * Y₂ + Y₃ * Y₃ + Y₄ * Y₄ + 2 * (Y₁ * Y₂ + Y₁ * Y₃ + Y₁ * Y₄ + Y₂ * Y₃ + Y₂ * Y₄ + Y₃ * Y₄) := by
    noncomm_ring
  rw [e]
  have h2 : ‖(2 : Mat)‖ ≤ 2 := by
    have : (2 : Mat) = (2 : ℂ) • (1 : Mat) := by rw [two_smul, one_add_one_eq_two]
    rw [this, norm_smul, Complex.norm_ofNat]
    nlinarith [norm_one_mat_le (N := N)]
  have hm : ∀ A B : Mat, ‖A * B‖ ≤ ‖A‖ * ‖B‖ := fun A B => norm_mul_le A B
  calc _ ≤ ‖Y₁ * Y₁ + Y₂ * Y₂ + Y₃ * Y₃ + Y₄ * Y₄‖ +
          ‖(2 : Mat) * (Y₁ * Y₂ + Y₁ * Y₃ + Y₁ * Y₄ + Y₂ * Y₃ + Y₂ * Y₄ + Y₃ * Y₄)‖ := norm_add_le _ _
    _ ≤ (‖Y₁‖ * ‖Y₁‖ + ‖Y₂‖ * ‖Y₂‖ + ‖Y₃‖ * ‖Y₃‖ + ‖Y₄‖ * ‖Y₄‖) +
          2 * (‖Y₁‖ * ‖Y₂‖ + ‖Y₁‖ * ‖Y₃‖ + ‖Y₁‖ * ‖Y₄‖ + ‖Y₂‖ * ‖Y₃‖ + ‖Y₂‖ * ‖Y₄‖ + ‖Y₃‖ * ‖Y₄‖) := by
        gcongr
        · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (hm _ _) (hm _ _))) (hm _ _))) (hm _ _))
        · refine (hm _ _).trans (mul_le_mul h2 ?_ (norm_nonneg _) (by norm_num))
          refine (norm_add_le _ _).trans (add_le_add ?_ (hm _ _))
          refine (norm_add_le _ _).trans (add_le_add ?_ (hm _ _))
          refine (norm_add_le _ _).trans (add_le_add ?_ (hm _ _))
          refine (norm_add_le _ _).trans (add_le_add ?_ (hm _ _))
          exact (norm_add_le _ _).trans (add_le_add (hm _ _) (hm _ _))
    _ = (‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖) ^ 2 := by ring

/-- **A product of four exponentials to the first order.** -/
theorem four_exp_first (Y₁ Y₂ Y₃ Y₄ : Mat) :
    ‖exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) * exp (Complex.I • Y₄) -
      (1 + Complex.I • (Y₁ + Y₂ + Y₃ + Y₄))‖ ≤
      Real.exp (‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖) - 1 - (‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖) := by
  have h1 := norm_four_exp_sub_le Y₁ Y₂ Y₃ Y₄
  have hq := norm_quad_le Y₁ Y₂ Y₃ Y₄
  set P := exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) * exp (Complex.I • Y₄)
  set S := Y₁ + Y₂ + Y₃ + Y₄
  set C := (Y₁ * Y₂ - Y₂ * Y₁) + (Y₁ * Y₃ - Y₃ * Y₁) + (Y₁ * Y₄ - Y₄ * Y₁) + (Y₂ * Y₃ - Y₃ * Y₂) +
    (Y₂ * Y₄ - Y₄ * Y₂) + (Y₃ * Y₄ - Y₄ * Y₃)
  set s := ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖
  clear_value P S C s
  have h2 : ‖(2 : ℂ)⁻¹ • (S ^ 2 + C)‖ ≤ s ^ 2 / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    linarith
  have e : P - (1 + Complex.I • S) = (P - (1 + Complex.I • S - (2 : ℂ)⁻¹ • S ^ 2 - (2 : ℂ)⁻¹ • C)) -
      (2 : ℂ)⁻¹ • (S ^ 2 + C) := by rw [smul_add]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have : phi3 s + s ^ 2 / 2 = Real.exp s - 1 - s := by unfold phi3; ring
  linarith

/-- **The plaquettes in the gauge of the cube**: `‖𝐔(∂p) - id‖ ≤ 3c'r²`, `r = a₀/a`. -/
theorem plaquette_gauge (Y₁ Y₂ Y₃ Y₄ : Mat) {c r : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 32) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (hS : ‖Y₁ + Y₂ + Y₃ + Y₄‖ ≤ 2 * c * r ^ 2) (hs : ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ ≤ 4 * c * r) :
    ‖exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) * exp (Complex.I • Y₄) - 1‖ ≤
      3 * c * r ^ 2 := by
  set s := ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖
  have hs0 : 0 ≤ s := by positivity
  have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; nlinarith
  have h1 := four_exp_first Y₁ Y₂ Y₃ Y₄
  have h2 : Real.exp s - 1 - s ≤ s ^ 2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hs1)
  have h3 : ‖Complex.I • (Y₁ + Y₂ + Y₃ + Y₄)‖ ≤ 2 * c * r ^ 2 := by rw [norm_I_smul]; exact hS
  have e : exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) * exp (Complex.I • Y₄) - 1 =
      (exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) * exp (Complex.I • Y₄) -
        (1 + Complex.I • (Y₁ + Y₂ + Y₃ + Y₄))) + Complex.I • (Y₁ + Y₂ + Y₃ + Y₄) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h4 : s ^ 2 ≤ 16 * c ^ 2 * r ^ 2 := by nlinarith
  have h5 : 16 * c ^ 2 * r ^ 2 ≤ c * r ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hc0 (sq_nonneg r)) (by linarith : (0 : ℝ) ≤ 1 / 16 - c)]
  linarith

/-- **The remainder `ρ` of the components** in the interior step. -/
theorem rho_vec_bound {W C8 CΔ qQ L CP δ₀ DL a θ Λ vs t1 t3 t4 : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (hC : 0 ≤ C8 + CΔ)
    (hq : 0 ≤ qQ) (hθΛ : 0 ≤ θ * Λ) (hvs : vs ≤ W * a * θ * Λ) (h1 : t1 ≤ (C8 + CΔ) / 8 * a⁻¹ ^ 2 * vs)
    (h3 : t3 ≤ L * CP * Real.exp (δ₀ * DL / 4) * a⁻¹ * θ * Λ) (h4 : t4 ≤ qQ * L ^ 2 * a⁻¹ ^ 2 * vs) :
    t1 + t3 + t4 ≤ (W * (1 + (C8 + CΔ) / 8 + qQ * L ^ 2) + L * CP * Real.exp (δ₀ * DL / 4)) * a⁻¹ * (θ * Λ) := by
  have hai : a⁻¹ ^ 2 * (W * a * θ * Λ) = W * a⁻¹ * (θ * Λ) := by field_simp
  have e1 : (C8 + CΔ) / 8 * a⁻¹ ^ 2 * vs ≤ (C8 + CΔ) / 8 * (W * a⁻¹ * (θ * Λ)) := by
    rw [← hai, mul_assoc]; gcongr
  have e4 : qQ * L ^ 2 * a⁻¹ ^ 2 * vs ≤ qQ * L ^ 2 * (W * a⁻¹ * (θ * Λ)) := by
    rw [← hai, mul_assoc]; gcongr
  have hWa : 0 ≤ W * a⁻¹ * (θ * Λ) := by positivity
  nlinarith

/-- **The modulus of the source**: `Λ₀ = 3LΛ` in both cases. -/
theorem lambda0_bound {a a' L z Hb S β : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (ha' : a / L ≤ a') (hz0 : 0 ≤ z) (hza : z ≤ a)
    (hH : 0 ≤ Hb) (hS : 0 ≤ S) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (d : ℝ)
    (hd : (z ≤ a' → d ≤ Hb * (z / a') ^ β) ∧ (a' < z → d ≤ 3 * S)) :
    d ≤ 3 * L * (Hb + S) * (z / a) ^ β := by
  have hL0 : 0 < L := by linarith
  have hza0 : 0 ≤ (z / a) ^ β := Real.rpow_nonneg (div_nonneg hz0 ha.le) _
  by_cases h : z ≤ a'
  · have h1 := modulus_near ha hL ha' hz0 h hza hH (le_refl 0) hβ0 hβ1
    simp only [mul_zero, add_zero] at h1
    have := hd.1 h
    have h2 : L * Hb * (z / a) ^ β ≤ 3 * L * (Hb + S) * (z / a) ^ β := by
      nlinarith [mul_nonneg (mul_nonneg hL0.le hH) hza0, mul_nonneg (mul_nonneg hL0.le hS) hza0]
    linarith
  · push Not at h
    have h1 := modulus_far ha hL (lt_of_le_of_lt ha' h) hza hS hβ0 hβ1
    have := hd.2 h
    nlinarith [mul_nonneg (mul_nonneg hL0.le hH) hza0]

/-- **The constant `B'_S(β, q_Q) = (C_I(β)(1 + 3L) + 2)W₂`.** -/
theorem schauder_vector_constant {CI L W2 θΛ V Λ₀ Z₀ Zβ m : ℝ} (hCI : 0 ≤ CI) (hL : 0 ≤ L) (hθΛ : 0 ≤ θΛ)
    (hZ0 : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hV : V ≤ W2 * θΛ) (hΛ : Λ₀ ≤ 3 * L * W2 * θΛ) (hV0 : 0 ≤ V) (hW2 : 0 ≤ W2)
    (hm : m ≤ Z₀ * (CI * (V + Λ₀)) + Zβ * (2 * V)) :
    m ≤ (CI * (1 + 3 * L) + 2) * W2 * (Z₀ + Zβ) * θΛ := by
  have h1 : CI * (V + Λ₀) ≤ CI * (1 + 3 * L) * W2 * θΛ := by nlinarith
  have h2 : Z₀ * (CI * (V + Λ₀)) ≤ Z₀ * (CI * (1 + 3 * L) * W2 * θΛ) := mul_le_mul_of_nonneg_left h1 hZ0
  have h3 : Zβ * (2 * V) ≤ Zβ * (2 * (W2 * θΛ)) := by nlinarith
  have hX : 0 ≤ W2 * θΛ := mul_nonneg hW2 hθΛ
  nlinarith [mul_nonneg (mul_nonneg hCI (by linarith : (0 : ℝ) ≤ 1 + 3 * L)) (mul_nonneg hZβ hX),
    mul_nonneg hZ0 hX]

end InteriorSchauder
end CoreLean

end
