module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.RCLike.Basic

/-!
# The derivative of a family of linear maps at a zero of its argument

For a family `A` of linear maps and a family `u` of vectors with `u x = 0`, the derivative of
`y ↦ A y (u y)` at `x` does not see the variation of `A`.

## Main statements

* `fderiv_clm_apply_of_apply_eq_zero`: the derivative is `A x ∘ u' x`, for continuous linear maps.
* `LinearMap.fderiv_apply_of_apply_eq_zero`: the derivative is that of `y ↦ A x (u y)`, for linear
  maps on a finite-dimensional space.

## Implementation notes

For linear maps on a finite-dimensional space the family is differentiable as a family of continuous
linear maps, which for an analytic family is `analyticAt_toContinuousLinearMap_iff`.  For second
derivatives, at a zero of second order, see `WeaklyContDiffAt.fderiv_fderiv_bilin_of_right_eq_zero`.
-/

@[expose] public section

/-- **The derivative of `y ↦ A y (u y)` at a zero of `u`** is `A x ∘ u' x`, for a family of
continuous linear maps `A`: only the vector is differentiated. -/
theorem fderiv_clm_apply_of_apply_eq_zero {𝕜 X V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {A : X → V →L[𝕜] W} {u : X → V} {x : X}
    (hA : DifferentiableAt 𝕜 A x) (hu : DifferentiableAt 𝕜 u x) (h0 : u x = 0) :
    fderiv 𝕜 (fun y ↦ A y (u y)) x = (A x).comp (fderiv 𝕜 u x) := by
  rw [fderiv_clm_apply hA hu, h0, map_zero, add_zero]

namespace LinearMap

variable {𝕜 X V W : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {A : X → V →ₗ[𝕜] W} {u : X → V} {x : X}

/-- **The derivative of `y ↦ A y (u y)` at a zero of `u`** is that of `y ↦ A x (u y)`: the family
of linear maps may be frozen. -/
theorem fderiv_apply_of_apply_eq_zero
    (hA : DifferentiableAt 𝕜 (fun y ↦ LinearMap.toContinuousLinearMap (A y)) x)
    (hu : DifferentiableAt 𝕜 u x) (h0 : u x = 0) :
    fderiv 𝕜 (fun y ↦ A y (u y)) x = fderiv 𝕜 (fun y ↦ A x (u y)) x :=
  (fderiv_clm_apply_of_apply_eq_zero hA hu h0).trans
    (fderiv_clm_apply_of_apply_eq_zero (differentiableAt_const _) hu h0).symm

end LinearMap
