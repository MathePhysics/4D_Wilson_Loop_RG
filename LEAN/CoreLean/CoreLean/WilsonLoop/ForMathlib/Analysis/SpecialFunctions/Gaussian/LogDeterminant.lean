module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.DetExp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Determinant

@[expose] public section

/-!
# The logarithm of a Gaussian integral: `(n/2) log(2π/γ) - ½ tr log(A/γ)`

For a positive invertible operator `A` of a real inner product space of dimension `n`,
`∫ e^{-⟪x, A x⟫/2} dx = (2π)^{n/2} det(A)^{-1/2}`
(`LinearMap.IsPositive.integral_exp_neg_inner_div_two`), so that

`log ∫ e^{-⟪x, A x⟫/2} dx = (n/2) log(2π) - ½ log det A = (n/2) log(2π/γ) - ½ tr X`

for every `γ > 0` and every logarithm `X` of `A/γ` (`exp X = γ⁻¹ A`): `log det A = n log γ + tr X`
(`ContinuousLinearMap.log_det_eq_trace_of_exp_eq`).

## Main statements

* `LinearMap.IsPositive.log_integral_exp_neg_inner_div_two`: the form with `log det A`.
* `LinearMap.IsPositive.log_integral_exp_neg_inner_div_two_eq_sub_trace`: the form with
  `tr log (A/γ)`.

## References

* Core `lem:determinant-polymers`(iii), the last step of its proof: "for a symmetric positive
  definite form on a real space of the dimension `N_S`, `∫ e^{-⟨A, Γ A⟩/2} dA = (2π)^{N_S/2}
  det Γ^{-1/2}` and `log det Γ = Tr log Γ = N_S log γ_r + Tr log (Γ/γ_r)`".
-/

open MeasureTheory Real Module
open scoped RealInnerProductSpace

namespace LinearMap.IsPositive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A : E →ₗ[ℝ] E}

/-- **The logarithm of the Gaussian integral of a positive invertible operator** `A`:
`log ∫ e^{-⟪x, A x⟫/2} dx = (dim E / 2) log(2π) - ½ log det A`. -/
theorem log_integral_exp_neg_inner_div_two (hA : A.IsPositive) (hA' : IsUnit A) :
    log (∫ x : E, exp (-⟪x, A x⟫ / 2)) =
      (finrank ℝ E : ℝ) / 2 * log (2 * π) - log (LinearMap.det A) / 2 := by
  have hdet := hA.det_pos hA'
  rw [hA.integral_exp_neg_inner_div_two hA', log_div (by positivity) (by positivity),
    log_rpow (by positivity), log_sqrt hdet.le]

/-- **The logarithm of the Gaussian integral as a trace of a logarithm** (Core
`lem:determinant-polymers`(iii)): for a positive invertible operator `A`, a number `γ > 0` and a
logarithm `X` of `A/γ` (`exp X = γ⁻¹ A`),
`log ∫ e^{-⟪x, A x⟫/2} dx = (dim E / 2) log(2π/γ) - ½ tr X`. -/
theorem log_integral_exp_neg_inner_div_two_eq_sub_trace (hA : A.IsPositive) (hA' : IsUnit A)
    {γ : ℝ} (hγ : 0 < γ) {X : E →L[ℝ] E}
    (hX : ((NormedSpace.exp X : E →L[ℝ] E) : E →ₗ[ℝ] E) = γ⁻¹ • A) :
    log (∫ x : E, exp (-⟪x, A x⟫ / 2)) =
      (finrank ℝ E : ℝ) / 2 * log (2 * π / γ) - LinearMap.trace ℝ E X / 2 := by
  have hdet : LinearMap.det A = γ ^ finrank ℝ E * LinearMap.det (γ⁻¹ • A) := by
    rw [LinearMap.det_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hγ.ne', one_pow, one_mul]
  have hpos : 0 < LinearMap.det (γ⁻¹ • A) := by
    rw [← hX]
    exact ContinuousLinearMap.det_exp_pos X
  rw [hA.log_integral_exp_neg_inner_div_two hA', hdet, log_mul (by positivity) hpos.ne',
    log_pow, ContinuousLinearMap.log_det_eq_trace_of_exp_eq hX, log_div (by positivity) hγ.ne']
  ring

end LinearMap.IsPositive
