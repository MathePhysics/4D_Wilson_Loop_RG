module

public import CoreLean.HoloOsgood2

@[expose] public section

/-! # Holomorphic maps of several variables are analytic, III: the multiple power series

For `f` complex differentiable on the closed polydisc of radius `R` about `c` and bounded there by `M`, the coefficients
`a_α ≔ (2πi)^{−n} ∯_{T(c,R)} Π_i (ζ_i − c_i)^{−(α_i+1)} f(ζ)` satisfy `‖a_α‖ ≤ M R^{−|α|}` (`norm_coeff_le`, the estimate
on the torus `norm_torusIntegral_le_of_norm_le_const`), and `f(z) = Σ_α Π_i (z_i − c_i)^{α_i} a_α` on the open polydisc
(`cauchy_series`): the Cauchy formula on the torus (`cauchy_torus`) with the kernel expanded (`kernel_expansion`), the
series integrated term by term (`hasSum_integral_of_summable_integral_norm`, the terms being bounded on the torus by
`M Π_i (|z_i − c_i|/R)^{α_i}`, a summable family by `hasSum_geom_multi`).
* `coeff`, `norm_coeff_le`, `cauchy_series`. -/

open Complex Set MeasureTheory Metric
open scoped Real

noncomputable section

namespace CoreLean
namespace HoloOsgood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The coefficient `a_α`** (see the module documentation). -/
def coeff {n : ℕ} (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) (R : ℝ) (α : Fin n → ℕ) : E :=
  ((2 * π * I) ^ n)⁻¹ • ∯ ζ in T(c, fun _ => R), (∏ i, (ζ i - c i)⁻¹ ^ (α i + 1)) • f ζ

lemma norm_torusMap_sub {n : ℕ} (c : Fin n → ℂ) {R : ℝ} (hR : 0 ≤ R) (θ : Fin n → ℝ) (i : Fin n) :
    ‖torusMap c (fun _ => R) θ i - c i‖ = R := by
  simp only [torusMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_two_pi_I_pow (n : ℕ) : ‖(2 * π * I) ^ n‖ = (2 * π) ^ n := by
  rw [norm_pow, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]

/-- **The estimate of the coefficients.** -/
theorem norm_coeff_le {n : ℕ} (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M)
    (hM : ∀ ζ ∈ closedPoly c (fun _ => R), ‖f ζ‖ ≤ M) (α : Fin n → ℕ) :
    ‖coeff f c R α‖ ≤ M * R⁻¹ ^ (∑ i, α i) := by
  have hb : ∀ θ : Fin n → ℝ, ‖(∏ i, (torusMap c (fun _ => R) θ i - c i)⁻¹ ^ (α i + 1)) •
      f (torusMap c (fun _ => R) θ)‖ ≤ R⁻¹ ^ (∑ i, α i + n) * M := fun θ => by
    rw [norm_smul, norm_prod]
    have e : ∏ i, ‖(torusMap c (fun _ => R) θ i - c i)⁻¹ ^ (α i + 1)‖ = R⁻¹ ^ (∑ i, α i + n) := by
      simp only [norm_pow, norm_inv, norm_torusMap_sub c hR.le θ]
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
      simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hM _ (torusMap_mem_closedPoly c (fun _ => hR.le) θ)) (by positivity)
  have ht := norm_torusIntegral_le_of_norm_le_const (c := c) (R := fun _ => R)
    (f := fun ζ => (∏ i, (ζ i - c i)⁻¹ ^ (α i + 1)) • f ζ) hb
  unfold coeff
  rw [norm_smul, norm_inv, norm_two_pi_I_pow]
  have h2π : 0 < (2 * π) ^ n := by positivity
  calc ((2 * π) ^ n)⁻¹ * ‖∯ ζ in T(c, fun _ => R), (∏ i, (ζ i - c i)⁻¹ ^ (α i + 1)) • f ζ‖
      ≤ ((2 * π) ^ n)⁻¹ * (((2 * π) ^ n * ∏ _i : Fin n, |R|) * (R⁻¹ ^ (∑ i, α i + n) * M)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = M * R⁻¹ ^ (∑ i, α i) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_pos hR, pow_add]
        field_simp
        rw [one_div, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, one_mul]

/-- **The multiple power series of a holomorphic map** (see the module documentation). -/
theorem cauchy_series {n : ℕ} (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M)
    (hd : DifferentiableOn ℂ f (closedPoly c (fun _ => R))) (hM : ∀ ζ ∈ closedPoly c (fun _ => R), ‖f ζ‖ ≤ M)
    (z : Fin n → ℂ) (hz : z ∈ openPoly c (fun _ => R)) :
    HasSum (fun α : Fin n → ℕ => (∏ i, (z i - c i) ^ α i) • coeff f c R α) (f z) := by
  set μ : Measure (Fin n → ℝ) := volume.restrict (Icc (0 : Fin n → ℝ) fun _ => 2 * π) with hμ
  haveI : IsFiniteMeasure μ := by rw [hμ]; exact isFiniteMeasure_restrict.2 (measure_Icc_lt_top).ne
  set ζf : (Fin n → ℝ) → Fin n → ℂ := torusMap c (fun _ => R) with hζf
  have hζc : ∀ θ i, ζf θ i - c i ≠ 0 := fun θ i h => by
    have := norm_torusMap_sub c hR.le θ i
    rw [← hζf, h, norm_zero] at this
    exact hR.ne this
  have hzc : ∀ θ i, ‖z i - c i‖ < ‖ζf θ i - c i‖ := fun θ i => by
    rw [hζf, norm_torusMap_sub c hR.le θ i]; exact hz i
  -- the terms of the expanded integrand
  set G : (Fin n → ℕ) → (Fin n → ℝ) → E := fun α θ => (∏ i, (R : ℂ) * exp (θ i * I) * I) •
    ((∏ i, (z i - c i) ^ α i * (ζf θ i - c i)⁻¹ ^ (α i + 1)) • f (ζf θ)) with hG
  have hfc : Continuous fun θ => f (ζf θ) :=
    hd.continuousOn.comp_continuous (by rw [hζf]; unfold torusMap; fun_prop)
      (torusMap_mem_closedPoly c (fun _ => hR.le))
  have hGc : ∀ α, Continuous (G α) := fun α => by
    refine Continuous.smul (by fun_prop) (Continuous.smul ?_ hfc)
    refine continuous_finsetProd _ fun i _ => Continuous.mul continuous_const ?_
    exact Continuous.pow (Continuous.inv₀ (by rw [hζf]; unfold torusMap; fun_prop) fun θ => hζc θ i) _
  -- the bound of the terms
  set q : (Fin n → ℕ) → ℝ := fun α => M * ∏ i, (‖z i - c i‖ / R) ^ α i with hq
  have hGb : ∀ α θ, ‖G α θ‖ ≤ q α := fun α θ => by
    rw [hG, norm_smul, norm_smul, norm_prod, norm_prod]
    have e1 : ∏ i : Fin n, ‖(R : ℂ) * exp (θ i * I) * I‖ = R ^ n := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_I, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e2 : ∏ i, ‖(z i - c i) ^ α i * (ζf θ i - c i)⁻¹ ^ (α i + 1)‖ =
        R⁻¹ ^ n * ∏ i, (‖z i - c i‖ / R) ^ α i := by
      have hc : R⁻¹ ^ n = ∏ _i : Fin n, R⁻¹ := by simp
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [norm_mul, norm_pow, norm_pow, norm_inv, hζf, norm_torusMap_sub c hR.le θ i, div_pow, pow_succ]
      field_simp
      rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hR.ne', one_pow, mul_one]
    rw [e1, e2]
    have hfM := hM _ (torusMap_mem_closedPoly c (fun _ => hR.le) θ)
    have hp : 0 ≤ ∏ i, (‖z i - c i‖ / R) ^ α i := Finset.prod_nonneg fun i _ => by positivity
    calc R ^ n * ((R⁻¹ ^ n * ∏ i, (‖z i - c i‖ / R) ^ α i) * ‖f (ζf θ)‖)
        = (∏ i, (‖z i - c i‖ / R) ^ α i) * ‖f (ζf θ)‖ := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, one_mul]
      _ ≤ (∏ i, (‖z i - c i‖ / R) ^ α i) * M := mul_le_mul_of_nonneg_left hfM hp
      _ = q α := by rw [hq]; ring
  -- the bounds are summable
  have hqs : Summable q := by
    have hgm := (hasSum_geom_multi n (fun i => ((‖z i - c i‖ / R : ℝ) : ℂ)) fun i => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hR]; exact hz i).1
    refine (hgm.mul_left M).congr fun α => ?_
    rw [hq, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- term by term integration
  have hint : ∀ α, Integrable (G α) μ := fun α =>
    (hGc α).continuousOn.integrableOn_Icc
  have hsumI : Summable fun α => ∫ θ, ‖G α θ‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun α => integral_nonneg fun θ => norm_nonneg _) (fun α => ?_)
      (hqs.mul_right (μ.real univ))
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun θ => ‖G α θ‖) (C := q α)
      (Filter.Eventually.of_forall fun θ => by rw [norm_norm]; exact hGb α θ)
    rw [Real.norm_of_nonneg (integral_nonneg fun θ => norm_nonneg _)] at this
    linarith
  have hS := hasSum_integral_of_summable_integral_norm hint hsumI
  -- the sum of the terms is the integrand of the Cauchy formula
  have hpt : ∀ θ, (∑' α, G α θ) = (∏ i, (R : ℂ) * exp (θ i * I) * I) •
      ((∏ i, (ζf θ i - z i)⁻¹) • f (ζf θ)) := fun θ => by
    have hk := (kernel_expansion (c := c) (z := z) (ζ := ζf θ) (hζc θ) (hzc θ)).2
    exact ((hk.smul_const (f (ζf θ))).const_smul (∏ i, (R : ℂ) * exp (θ i * I) * I)).tsum_eq
  simp only [hpt] at hS
  have hcau := cauchy_torus n f c (fun _ => R) (fun _ => hR) hd z hz
  have hI : (∫ θ, (∏ i, (R : ℂ) * exp (θ i * I) * I) • ((∏ i, (ζf θ i - z i)⁻¹) • f (ζf θ)) ∂μ) =
      (2 * π * I) ^ n • f z := hcau
  rw [hI] at hS
  have h2 : (2 * π * I) ^ n ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, I_ne_zero])
  have hfin := hS.const_smul ((2 * π * I) ^ n)⁻¹
  rw [smul_smul, inv_mul_cancel₀ h2, one_smul] at hfin
  refine hfin.congr_fun fun α => ?_
  -- the term of `α` is `(z − c)^α • a_α`
  unfold coeff
  rw [smul_comm]
  congr 1
  show _ = ∫ θ, G α θ ∂μ
  simp only [hG]
  rw [← torusIntegral_smul]
  unfold torusIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  have key : (∏ i, (R : ℂ) * exp ((θ i : ℂ) * I) * I) * ((∏ i, (z i - c i) ^ α i) *
      ∏ i, (torusMap c (fun _ => R) θ i - c i)⁻¹ ^ (α i + 1)) =
      (∏ i, (R : ℂ) * exp ((θ i : ℂ) * I) * I) *
        ∏ i, ((z i - c i) ^ α i * (torusMap c (fun _ => R) θ i - c i)⁻¹ ^ (α i + 1)) := by
    rw [Finset.prod_mul_distrib (f := fun i => (z i - c i) ^ α i)]
  simp only [smul_smul]
  exact congrArg (· • f (torusMap c (fun _ => R) θ)) key

end HoloOsgood
end CoreLean
