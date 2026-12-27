module

public import CoreLean.WilsonLoop.ForMathlib.Probability.ExpNormSq
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormExp

/-!
# The standard Gaussian integral of the exponential of a form of low rank

The step E of the proof of `lem:activity-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`)
integrates `e^{⟨X, 𝒦X⟩}` against the standard Gaussian measure `μ₀` of all the fields `X`, where
`𝒦` reads `X` through the source on the bonds of `Z₀`, so that its rank is at most `2 dim E₁`, and
has a small norm.  The bound depends on the rank and not on the dimension of the space of the
fields.  This file states it for the standard Gaussian measure `ProbabilityTheory.stdGaussian` of a
finite-dimensional real inner product space, from the statement for the Gaussian measure of a
positive definite form (`ForMathlib/Probability/GaussianFormExp.lean`) and
`ProbabilityTheory.stdGaussian_eq_gaussianOfForm`.

## Main statements

* `ProbabilityTheory.integral_exp_half_comp_stdGaussian_le`: `∫ e^{K(Lx)/2} dμ₀ ≤ (1-θ)^{-dim F/2}`
  for `L : V → F` and a quadratic form `K` on `F` with `K(Lx) ≤ θ‖x‖²`, `0 ≤ θ < 1`;
  `integrable_exp_half_comp_stdGaussian`: the integral converges.
* `ProbabilityTheory.integral_exp_norm_sq_add_norm_sq_stdGaussian_le`: for two linear maps
  `B₁, B₂ : V → E^*` with `‖Bᵢ x‖ ≤ cᵢ‖x‖` and `ϱ = a₁c₁² + a₂c₂² ≤ 1/4`,
  `∫ e^{a₁‖B₁x‖² + a₂‖B₂x‖²} dμ₀ ≤ e^{4ϱ dim E}`: the real and the imaginary part of the source;
  `integrable_exp_norm_sq_add_norm_sq_stdGaussian`: the integral converges.

## References

* Core, `lem:activity-term` (the proof, step E), `lem:data-mean`(iii).
-/

@[expose] public section

open MeasureTheory Module InnerProductSpace

noncomputable section

namespace ProbabilityTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `e^{K(Lx)/2}` is integrable for the standard Gaussian measure of `V`, for a linear map
`L : V → F` and a quadratic form `K` on `F` with `K(Lx) ≤ θ‖x‖²`, `θ < 1`: it is at most
`e^{θ‖x‖²/2}` (`integrable_exp_mul_norm_sq_stdGaussian`). -/
theorem integrable_exp_half_comp_stdGaussian {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : QuadraticForm ℝ F} {L : V →ₗ[ℝ] F} {θ : ℝ} (hθ : θ < 1)
    (hK : ∀ x, K (L x) ≤ θ * ‖x‖ ^ 2) :
    Integrable (fun x ↦ Real.exp (K (L x) / 2)) (stdGaussian V) := by
  refine (integrable_exp_mul_norm_sq_stdGaussian (by linarith : θ / 2 < 1 / 2)).mono'
    (Real.continuous_exp.comp ((QuadraticMap.continuous_of_finiteDimensional
      (K.comp L)).div_const 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  linarith [hK x]

/-- **The standard Gaussian integral of the exponential of a form which reads the field through a
linear map to a space of small dimension** (Core, `lem:activity-term`, step E):
`∫ e^{K(Lx)/2} dμ₀(x) ≤ (1 - θ)^{-dim F/2}` for `L : V → F` and a quadratic form `K` on `F` with
`K(Lx) ≤ θ‖x‖²`, `0 ≤ θ < 1`.  In the Core `L` is `X ↦ (B₁X, B₂X)`, the real and the imaginary
part of the source, so that `dim F = 2 dim E₁`. -/
theorem integral_exp_half_comp_stdGaussian_le {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {K : QuadraticForm ℝ F} {L : V →ₗ[ℝ] F} {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ : θ < 1) (hK : ∀ x, K (L x) ≤ θ * ‖x‖ ^ 2) :
    ∫ x, Real.exp (K (L x) / 2) ∂stdGaussian V ≤ (1 - θ) ^ (-(finrank ℝ F / 2 : ℝ)) := by
  rw [stdGaussian_eq_gaussianOfForm]
  exact integral_exp_half_comp_gaussianOfForm_le (posDef_toQuadraticMap_innerₗ V) hθ₀ hθ
    fun x ↦ by simpa using hK x

section Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B₁ B₂ : V →L[ℝ] StrongDual ℝ E} {a₁ a₂ c₁ c₂ : ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The form `a₁‖B₁x‖² + a₂‖B₂x‖²` is half of a quadratic form of the pair `(B₁x, B₂x)`, read in
`E × E` through the theorem of Riesz, and it is at most `(a₁c₁² + a₂c₂²)‖x‖²`. -/
private theorem exists_quadraticForm_pair (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : ∀ x, ‖B₁ x‖ ≤ c₁ * ‖x‖) (h₂ : ∀ x, ‖B₂ x‖ ≤ c₂ * ‖x‖) :
    ∃ (K : QuadraticForm ℝ (E × E)) (L : V →ₗ[ℝ] E × E),
      (∀ x, K (L x) / 2 = a₁ * ‖B₁ x‖ ^ 2 + a₂ * ‖B₂ x‖ ^ 2) ∧
        ∀ x, K (L x) ≤ 2 * (a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2) * ‖x‖ ^ 2 := by
  let N : QuadraticForm ℝ E := LinearMap.BilinMap.toQuadraticMap (innerₗ E)
  let J : StrongDual ℝ E →ₗ[ℝ] E := (toDual ℝ E).symm.toLinearEquiv.toLinearMap
  have hJ : ∀ ℓ, N (J ℓ) = ‖ℓ‖ ^ 2 := fun ℓ ↦ by simp [N, J]
  let K : QuadraticForm ℝ (E × E) := (2 * a₁) • N.comp (LinearMap.fst ℝ E E) +
    (2 * a₂) • N.comp (LinearMap.snd ℝ E E)
  let L : V →ₗ[ℝ] E × E := (J ∘ₗ B₁.toLinearMap).prod (J ∘ₗ B₂.toLinearMap)
  have hK : ∀ x, K (L x) = 2 * a₁ * ‖B₁ x‖ ^ 2 + 2 * a₂ * ‖B₂ x‖ ^ 2 := fun x ↦ by
    simp only [K, L, _root_.add_apply, _root_.smul_apply, QuadraticMap.comp_apply,
      LinearMap.prod_apply, Function.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.comp_apply, hJ, smul_eq_mul, ContinuousLinearMap.coe_coe]
  refine ⟨K, L, fun x ↦ by rw [hK]; ring, fun x ↦ ?_⟩
  have e₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h₁ x) 2) ha₁
  have e₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h₂ x) 2) ha₂
  rw [hK]
  linarith

/-- `e^{a₁‖B₁x‖² + a₂‖B₂x‖²}` is integrable for the standard Gaussian measure if
`‖Bᵢ x‖ ≤ cᵢ‖x‖` and `a₁c₁² + a₂c₂² < 1/2`. -/
theorem integrable_exp_norm_sq_add_norm_sq_stdGaussian (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : ∀ x, ‖B₁ x‖ ≤ c₁ * ‖x‖) (h₂ : ∀ x, ‖B₂ x‖ ≤ c₂ * ‖x‖)
    (hϱ : a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2 < 1 / 2) :
    Integrable (fun x ↦ Real.exp (a₁ * ‖B₁ x‖ ^ 2 + a₂ * ‖B₂ x‖ ^ 2)) (stdGaussian V) := by
  obtain ⟨K, L, hK, hKθ⟩ := exists_quadraticForm_pair ha₁ ha₂ h₁ h₂
  simp_rw [← hK]
  exact integrable_exp_half_comp_stdGaussian (by linarith) hKθ

/-- **The standard Gaussian integral of the exponential of the norms of two linear maps into a dual
space** (Core, `lem:activity-term`, step E): if `‖Bᵢ x‖ ≤ cᵢ‖x‖`, `Bᵢ : V → E^*`, and
`ϱ = a₁c₁² + a₂c₂² ≤ 1/4`, then `∫ e^{a₁‖B₁x‖² + a₂‖B₂x‖²} dμ₀(x) ≤ e^{4ϱ dim E}`, with no
dependence on the dimension of `V`.  In the Core `B₁`, `B₂` are the real and the imaginary part of
the source `B(s)`. -/
theorem integral_exp_norm_sq_add_norm_sq_stdGaussian_le (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : ∀ x, ‖B₁ x‖ ≤ c₁ * ‖x‖) (h₂ : ∀ x, ‖B₂ x‖ ≤ c₂ * ‖x‖)
    (hϱ : a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2 ≤ 1 / 4) :
    ∫ x, Real.exp (a₁ * ‖B₁ x‖ ^ 2 + a₂ * ‖B₂ x‖ ^ 2) ∂stdGaussian V ≤
      Real.exp (4 * (a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2) * finrank ℝ E) := by
  obtain ⟨K, L, hK, hKθ⟩ := exists_quadraticForm_pair ha₁ ha₂ h₁ h₂
  have hϱ₀ : 0 ≤ a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2 := by positivity
  simp_rw [← hK]
  refine (integral_exp_half_comp_stdGaussian_le (θ := 2 * (a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2))
    (by positivity) (by linarith) hKθ).trans ?_
  refine (Real.one_sub_rpow_neg_le_exp (by positivity) (by linarith) (by positivity)).trans_eq ?_
  rw [finrank_prod]
  push_cast
  ring_nf

end Pair

end ProbabilityTheory
