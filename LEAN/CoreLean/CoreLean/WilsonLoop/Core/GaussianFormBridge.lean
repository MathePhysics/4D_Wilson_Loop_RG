module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import CoreLean.GaussDensity
public import CoreLean.Vendor.GaussianIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

@[expose] public section

/-!
# The Gaussian measure of a form: bridges to upstream and to `multivariateGaussian`

`ProbabilityTheory.gaussianOfForm Q` (`ForMathlib/Probability/GaussianForm.lean`) is the measure
`Z⁻¹ e^{-Q/2} dx` of a positive definite quadratic form, the measure `μ_C` of the Core
(`def:unit-form`(iii)).  This file connects it with the two other descriptions in the library:

* upstream's density measure `CoreLean.ComplexGauss.gaussM A` on `ι → ℝ`
  (`GaussDensity.lean`), of the density `det(A/2π)^{1/2} e^{-⟨x, Ax⟩/2}`, whose image in
  `EuclideanSpace ℝ ι` upstream identifies with Mathlib's `multivariateGaussian 0 A⁻¹` by
  computing its characteristic function (`CoreLean.ComplexGauss.gaussM_eq`);
* upstream's normalised density of a positive definite bilinear form with respect to a Haar
  measure, in `CoreLean.WalkLocal.retainedFluctuation_normalized_gaussian`.

## Main statements

* `ProbabilityTheory.integral_exp_neg_half_eq_inv_re_root`: the normalisation
  `∫ e^{-Q/2} = det(A/2π)^{-1/2}` on `ι → ℝ`, `A` the matrix of `Q`.
* `ProbabilityTheory.gaussianOfForm_eq_gaussM`: on `ι → ℝ`, `μ_Q = gaussM A`.
* `Matrix.PosDef.integral_cexp_quadratic_form_zero`: upstream's vendored complex Gaussian
  integral `Balaban.integral_cexp_quadratic_form` at a zero linear term is the real one,
  `Matrix.PosDef.integral_exp_neg_dotProduct_mulVec_div_two`.
* `ProbabilityTheory.map_gaussianOfForm_eq_multivariateGaussian`: **in linear coordinates
  `e : E ≃L[ℝ] (ι → ℝ)`, the image of `μ_Q` is `multivariateGaussian 0 A⁻¹`**, `A` the matrix of
  `Q ∘ e⁻¹`; so `μ_Q` is the centred Gaussian with the covariance `Q⁻¹`.
* `ProbabilityTheory.retainedFluctuationMeasure_eq_gaussianOfForm`: upstream's measure of
  `retainedFluctuation_normalized_gaussian` is `μ_Q` for `Q = B.toQuadraticMap`.

## Implementation notes

The identification with `multivariateGaussian` rests on upstream's characteristic-function
computation; a proof within Mathlib would compute it directly, after which this file reduces to
the bridges to upstream.
-/

open MeasureTheory Matrix WithLp
open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

open Measure CoreLean.ComplexGauss

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upstream's Gaussian density of the matrix of `Q` is `det(A/2π)^{1/2} e^{-Q/2}`. -/
theorem gdens_toMatrix' (Q : QuadraticForm ℝ (ι → ℝ)) (x : ι → ℝ) :
    gdens Q.toMatrix' x = (root (cM Q.toMatrix')).re * Real.exp (-Q x / 2) := by
  rw [gdens, Q.apply_eq_dotProduct_toMatrix']
  ring_nf

/-- **The normalisation of the Gaussian of a positive definite form** on `ι → ℝ`:
`∫ e^{-Q/2} = det(A/2π)^{-1/2}`, the inverse of the normalisation of upstream's density. -/
theorem integral_exp_neg_half_eq_inv_re_root {Q : QuadraticForm ℝ (ι → ℝ)} (hQ : Q.PosDef) :
    ∫ x, Real.exp (-Q x / 2) = ((root (cM Q.toMatrix')).re)⁻¹ := by
  have hA : Q.toMatrix'.PosDef := QuadraticForm.posDef_toMatrix' hQ
  -- `gaussM` is a probability measure, being the preimage of one
  have := isFiniteMeasure_gaussM hA
  have hone : ∫ x, gdens Q.toMatrix' x = 1 := by
    have h1 : gaussM Q.toMatrix' Set.univ = 1 := by
      have := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ μ Set.univ) (gaussM_eq hA)
      simpa [map_apply (measurable_toLp 2 _) MeasurableSet.univ] using this
    rw [gaussM, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gdens hA)
        (Filter.Eventually.of_forall (gdens_nonneg hA))] at h1
    exact ENNReal.ofReal_eq_one.1 h1
  simp only [gdens_toMatrix', integral_const_mul] at hone
  exact eq_inv_of_mul_eq_one_right hone

/-- **On `ι → ℝ`, the Gaussian of a positive definite form is upstream's density measure**
`gaussM A = det(A/2π)^{1/2} e^{-⟨x, Ax⟩/2} dx`, `A` the matrix of `Q`. -/
theorem gaussianOfForm_eq_gaussM {Q : QuadraticForm ℝ (ι → ℝ)} (hQ : Q.PosDef) :
    gaussianOfForm Q = gaussM Q.toMatrix' := by
  rw [gaussianOfForm, Measure.tilted, gaussM, integral_exp_neg_half_eq_inv_re_root hQ]
  congr 1
  funext x
  rw [gdens_toMatrix', div_inv_eq_mul, mul_comm]

end Coordinates

/-! ### The identification with `multivariateGaussian` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Gaussian measure of a positive definite form is the multivariate Gaussian with the
inverse covariance** (Core, `def:unit-form`(iii)): in linear coordinates `e : E ≃L[ℝ] (ι → ℝ)`,
the image of `μ_Q` is `multivariateGaussian 0 A⁻¹`, `A = (Q ∘ e⁻¹).toMatrix'` the matrix of `Q`. -/
theorem map_gaussianOfForm_eq_multivariateGaussian {Q : QuadraticForm ℝ E} (hQ : Q.PosDef)
    (e : E ≃L[ℝ] (ι → ℝ)) :
    (gaussianOfForm Q).map (fun x ↦ toLp 2 (e x)) =
      multivariateGaussian 0 (QuadraticForm.toMatrix' (Q.comp (e.symm : (ι → ℝ) →ₗ[ℝ] E)))⁻¹ := by
  have hQ' := hQ.comp_of_injective (f := (e.symm : (ι → ℝ) →ₗ[ℝ] E)) e.symm.injective
  rw [← gaussM_eq (QuadraticForm.posDef_toMatrix' hQ'), ← gaussianOfForm_eq_gaussM hQ',
    ← map_gaussianOfForm, map_map (measurable_toLp 2 _) e.continuous.measurable]
  rfl

/-- **Upstream's normalised Gaussian is `μ_Q`**: for a bilinear form `B` and a Haar measure `μ`,
the measure `μ.withDensity (e^{-B(x, x)/2} / ∫⁻ e^{-B(y, y)/2})` of
`CoreLean.WalkLocal.retainedFluctuation_normalized_gaussian` is the Gaussian measure of the
quadratic form `x ↦ B(x, x)`.  For `B` symmetric and positive definite, upstream's exponential
moment is then `ProbabilityTheory.integral_exp_associated_gaussianOfForm`. -/
theorem retainedFluctuationMeasure_eq_gaussianOfForm (B : LinearMap.BilinForm ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-(B x x / 2))) /
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(B y y / 2))) ∂μ) = gaussianOfForm B.toQuadraticMap := by
  simp_rw [← withDensity_eq_gaussianOfForm μ, LinearMap.BilinMap.toQuadraticMap_apply, neg_div]

end ProbabilityTheory

/-- **Upstream's vendored complex Gaussian integral at a zero linear term is the real one**:
`Balaban.integral_cexp_quadratic_form` with `J = 0` is the real Gaussian integral
`∫ e^{-y ⬝ A y / 2} dy = (2π)^{|ι|/2} / √(det A)`
(`Matrix.PosDef.integral_exp_neg_dotProduct_mulVec_div_two`). -/
theorem Matrix.PosDef.integral_cexp_quadratic_form_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∫ φ : ι → ℝ, Complex.exp (-(1 / 2 : ℂ) * ((φ ⬝ᵥ A *ᵥ φ : ℝ) : ℂ) +
        ∑ i, (0 : ι → ℂ) i * (φ i : ℂ)) =
      ((∫ y : ι → ℝ, Real.exp (-(y ⬝ᵥ A *ᵥ y) / 2) : ℝ) : ℂ) := by
  classical
  rw [Balaban.integral_cexp_quadratic_form A hA 0, hA.integral_exp_neg_dotProduct_mulVec_div_two]
  simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, Complex.exp_zero, mul_one]
  rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity), div_eq_inv_mul, Complex.ofReal_inv]
  push_cast
  ring_nf
