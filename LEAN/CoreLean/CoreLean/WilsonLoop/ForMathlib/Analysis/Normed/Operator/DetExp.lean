module

public import Mathlib.LinearAlgebra.Trace
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# `det (exp X) = exp (tr X)` for an operator of a finite-dimensional space

For a continuous linear map `X` of a finite-dimensional normed space over `ℝ` or `ℂ`,
`det (exp X) = exp (tr X)`.  Hence, over `ℝ`, `det (exp X) > 0` and `log det A = tr X` for every
logarithm `X` of `A` (`exp X = A`): **the logarithm of the determinant is the trace of the
logarithm**, whatever logarithm is taken.

## Main statements

* `ContinuousLinearMap.det_exp`: `det (exp X) = exp (tr X)`.
* `ContinuousLinearMap.det_exp_pos`: over `ℝ`, `det (exp X) > 0`.
* `ContinuousLinearMap.log_det_eq_trace_of_exp_eq`: over `ℝ`, `log det A = tr X` if `exp X = A`.

## Implementation notes

The matrix of `X` in a basis is a continuous ring homomorphism of the operators to the matrices,
so it commutes with the exponential (`NormedSpace.map_exp`), and the statement is `Matrix.det_exp`.
The `ℓ^∞` operator norm on the matrices is a local instance in the proof only.

The logarithm is characterised by `exp X = A`, not computed: for a symmetric positive definite `A`
the logarithm of the Core is a symmetric operator determined by this equation.  The walk
expansions of the Core give a logarithm in the form `ContinuousLinearMap.IsLogOn`, a complex
operator with a complex trace; restricting it to a real form to get such an `X` is not yet in
Lean.

A Mathlib candidate, next to `Matrix.det_exp`.

## References

* Core `lem:determinant-polymers`(iii): `log det Γ = Tr log Γ`.
-/

@[expose] public section

open NormedSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

section LinftyOpNorm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The matrix of an operator in a basis commutes with the exponential (for the `ℓ^∞` operator norm
on the matrices). -/
private theorem toMatrix_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E)
    (X : E →L[𝕜] E) :
    LinearMap.toMatrix b b ((exp X : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      exp (LinearMap.toMatrix b b (X : E →ₗ[𝕜] E)) := by
  have := FiniteDimensional.completeSpace 𝕜 (E →L[𝕜] E)
  let f : (E →L[𝕜] E) →ₐ[𝕜] Matrix ι ι 𝕜 :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      { toRingHom := ContinuousLinearMap.toLinearMapRingHom, commutes' := fun _ ↦ rfl }
  have hf : Continuous f := (f.toLinearMap).continuous_of_finiteDimensional
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := 𝕜) f hf X
    (by simp [NormedSpace.expSeries_radius_eq_top])

end LinftyOpNorm

/-- **`det (exp X) = exp (tr X)`** for an operator `X` of a finite-dimensional normed space over
`ℝ` or `ℂ` (`Matrix.det_exp` in a basis). -/
theorem det_exp (X : E →L[𝕜] E) :
    LinearMap.det ((exp X : E →L[𝕜] E) : E →ₗ[𝕜] E) = exp (LinearMap.trace 𝕜 E X) := by
  let b := Module.finBasis 𝕜 E
  rw [← LinearMap.det_toMatrix b, toMatrix_exp, Matrix.det_exp, LinearMap.trace_eq_matrix_trace 𝕜 b]

/-- **`det (exp X) > 0`** for an operator `X` of a finite-dimensional real normed space. -/
theorem det_exp_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (X : F →L[ℝ] F) : 0 < LinearMap.det ((exp X : F →L[ℝ] F) : F →ₗ[ℝ] F) := by
  rw [det_exp, ← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos _

/-- **The logarithm of the determinant is the trace of the logarithm**: if `exp X = A` for an
operator `X` of a finite-dimensional real normed space, then `log det A = tr X`. -/
theorem log_det_eq_trace_of_exp_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {X : F →L[ℝ] F} {A : F →ₗ[ℝ] F}
    (h : ((exp X : F →L[ℝ] F) : F →ₗ[ℝ] F) = A) :
    Real.log (LinearMap.det A) = LinearMap.trace ℝ F X := by
  rw [← h, det_exp, ← Real.exp_eq_exp_ℝ, Real.log_exp]

end ContinuousLinearMap
