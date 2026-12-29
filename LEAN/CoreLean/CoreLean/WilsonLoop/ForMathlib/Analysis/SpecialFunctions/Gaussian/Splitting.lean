module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Group.Integral
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.SchurComplement

/-!
# The Gaussian integral over a subspace, by completing the square

For a quadratic form `Q` on a real vector space `E` and a linear map `ι : E' →ₗ E` from a
finite-dimensional space along which `Q ∘ ι` is nondegenerate, completing the square
(`QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement`) splits the Gaussian weight,

`e^{-Q(ι x + y)/2} = e^{-S(y)/2} e^{-(Q ∘ ι)(x + a y)/2}`,

`a` the shift and `S` the Schur complement of `Q` along `ι`.  So the integral over `x` of the
weight times a function `φ` of `x` is `e^{-S(y)/2}` times the integral of `φ` against the weight
of `Q ∘ ι` centred at `-a y`, for every measure; and, with the translation invariance of the
measure,

`∫ e^{-Q(ι x + y)/2} dμ(x) = (∫ e^{-(Q ∘ ι)(x)/2} dμ(x)) e^{-S(y)/2}`.

This is the integral over the inner field of the splitting of the Gaussian weight of a step of
the Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:gaussian-splitting`), and, with
the function `φ`, the passage to the inner integral `𝖨` of `def:inner-integral`, whose integrand
carries the characteristic functions of the fluctuation and the exponent `Θ`.  For a Lebesgue
measure and `Q ∘ ι` positive definite the first factor is `det(2π (Q ∘ ι)⁻¹)^{1/2}` in orthonormal
coordinates (`QuadraticMap.PosDef.integral_exp_neg_div_two_eq`, `Gaussian/Analytic.lean`).

## Main statements

* `QuadraticForm.exp_neg_half_apply_add`: the splitting of the Gaussian weight.
* `QuadraticForm.integral_smul_exp_neg_half_apply_add`: the weighted integral over `x`, for every
  measure and every function `φ` with values in a real normed space.
* `QuadraticForm.integral_exp_neg_half_apply_add`: the Gaussian integral over `x`, for a
  translation invariant measure.

## References

* Core, `lem:gaussian-splitting`, `def:inner-integral`; upstream's matrix form
  `CoreLean.gaussian_splitting_integral` (`CoreLean/GaussianSplitting.lean`).

A Mathlib candidate.
-/

@[expose] public section

open MeasureTheory QuadraticMap

namespace QuadraticForm

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [FiniteDimensional ℝ E'] {Q : QuadraticForm ℝ E} {ι : E' →ₗ[ℝ] E}

/-- **The splitting of the Gaussian weight** (Core `lem:gaussian-splitting`,
`eq:gaussian-splitting`): `e^{-Q(ι x + y)/2} = e^{-S(y)/2} e^{-(Q ∘ ι)(x + a y)/2}`, with the shift
`a` (`schurShift`) and the Schur complement `S` (`schurComplement`); the first factor is a function
of `y` alone. -/
theorem exp_neg_half_apply_add (h : (associated (Q.comp ι)).Nondegenerate) (x : E') (y : E) :
    Real.exp (-Q (ι x + y) / 2) =
      Real.exp (-schurComplement Q ι y / 2) *
        Real.exp (-(Q.comp ι) (x + schurShift Q ι y) / 2) := by
  rw [apply_add_eq_comp_add_schurShift_add_schurComplement h, neg_add, add_div, Real.exp_add,
    mul_comm]

section Integral

variable [MeasurableSpace E'] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The weighted Gaussian integral over the variable of `E'`** (Core `lem:gaussian-splitting`,
`def:inner-integral`): for every measure `μ` on `E'` and every function `φ` on `E'`,
`∫ e^{-Q(ι x + y)/2} φ(x) dμ(x) = e^{-S(y)/2} ∫ e^{-(Q ∘ ι)(x + a y)/2} φ(x) dμ(x)`: the weight of
the variable `x` is that of `Q ∘ ι` centred at `-a y`, and the Schur complement is a factor of the
variable `y`.  No integrability is needed: the two integrands differ by a constant factor. -/
theorem integral_smul_exp_neg_half_apply_add (h : (associated (Q.comp ι)).Nondegenerate)
    (μ : Measure E') (φ : E' → F) (y : E) :
    ∫ x, Real.exp (-Q (ι x + y) / 2) • φ x ∂μ =
      Real.exp (-schurComplement Q ι y / 2) •
        ∫ x, Real.exp (-(Q.comp ι) (x + schurShift Q ι y) / 2) • φ x ∂μ := by
  simp_rw [exp_neg_half_apply_add h, mul_smul]
  exact integral_smul _ _

variable [MeasurableAdd E']

/-- **The Gaussian integral over the variable of `E'`** (Core `lem:gaussian-splitting`): for a
translation invariant measure `μ` on `E'`,
`∫ e^{-Q(ι x + y)/2} dμ(x) = (∫ e^{-(Q ∘ ι)(x)/2} dμ(x)) e^{-S(y)/2}`, `S` the Schur complement:
`integral_smul_exp_neg_half_apply_add` at `φ = 1`, the shift being absorbed by the invariance.
For a Lebesgue measure and `Q ∘ ι` positive definite the first factor is
`det(2π (Q ∘ ι)⁻¹)^{1/2}` in orthonormal coordinates
(`QuadraticMap.PosDef.integral_exp_neg_div_two_eq`). -/
theorem integral_exp_neg_half_apply_add (h : (associated (Q.comp ι)).Nondegenerate)
    (μ : Measure E') [μ.IsAddRightInvariant] (y : E) :
    ∫ x, Real.exp (-Q (ι x + y) / 2) ∂μ =
      (∫ x, Real.exp (-(Q.comp ι) x / 2) ∂μ) * Real.exp (-schurComplement Q ι y / 2) := by
  have h₁ := integral_smul_exp_neg_half_apply_add h μ (fun _ ↦ (1 : ℝ)) y
  simp only [smul_eq_mul, mul_one] at h₁
  rw [h₁, mul_comm,
    integral_add_right_eq_self (fun x ↦ Real.exp (-(Q.comp ι) x / 2)) (schurShift Q ι y)]

end Integral

end QuadraticForm
