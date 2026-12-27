module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormSqForm
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# The density of the standard Gaussian measure

Mathlib defines the standard Gaussian measure of a finite-dimensional real inner product space
(`ProbabilityTheory.stdGaussian`) through the coordinates of an orthonormal basis.  It is the
Gaussian measure `Z⁻¹ e^{-Q/2} dx` (`ProbabilityTheory.gaussianOfForm`) of the form `Q = ‖·‖²`, so
that the statements on Gaussian measures of positive definite forms apply to it.

## Main statements

* `ProbabilityTheory.stdGaussian_eq_gaussianOfForm`: the standard Gaussian measure is the Gaussian
  measure of `‖·‖²`.
-/

@[expose] public section

open MeasureTheory Module InnerProductSpace Complex

namespace ProbabilityTheory

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The standard Gaussian measure is the Gaussian measure of the form `‖x‖²`**: it has the
density `Z⁻¹ e^{-‖x‖²/2}`.  Both have the characteristic function `e^{-‖t‖²/2}`. -/
theorem stdGaussian_eq_gaussianOfForm :
    stdGaussian V = gaussianOfForm (LinearMap.BilinMap.toQuadraticMap (innerₗ V)) := by
  have := isProbabilityMeasure_gaussianOfForm (posDef_toQuadraticMap_innerₗ V)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have h (c : ℂ) := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := V) (b := 1 / 2) (by simp) c t
  have hZ : ((∫ y : V, Real.exp (-LinearMap.BilinMap.toQuadraticMap (innerₗ V) y / 2) : ℝ) : ℂ) =
      (Real.pi / (1 / 2 : ℂ)) ^ (finrank ℝ V / 2 : ℂ) := by
    rw [← GaussianFourier.integral_cexp_neg_mul_sq_norm (by simp), ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [toQuadraticMap_innerₗ_apply]
    push_cast
    ring_nf
  rw [charFun_stdGaussian, charFun_apply, integral_gaussianOfForm]
  have hdens : ∀ v : V, (Real.exp (-LinearMap.BilinMap.toQuadraticMap (innerₗ V) v / 2) /
      ∫ y : V, Real.exp (-LinearMap.BilinMap.toQuadraticMap (innerₗ V) y / 2)) •
        cexp (⟪v, t⟫_ℝ * I) =
      ((Real.pi / (1 / 2 : ℂ)) ^ (finrank ℝ V / 2 : ℂ))⁻¹ *
        cexp (-(1 / 2) * (‖v‖ : ℂ) ^ 2 + I * ⟪t, v⟫_ℝ) := fun v ↦ by
    rw [real_smul, ofReal_div, hZ, div_mul_eq_mul_div, div_eq_inv_mul, ofReal_exp,
      ← Complex.exp_add, real_inner_comm]
    simp only [toQuadraticMap_innerₗ_apply]
    push_cast
    ring_nf
  simp_rw [hdens]
  rw [integral_const_mul, h, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]
  simp only [I_sq]
  ring_nf

end ProbabilityTheory
