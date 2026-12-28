module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.SingularValues

/-!
# Approximation numbers in finite dimension

Between finite-dimensional inner product spaces, the approximation numbers
`ContinuousLinearMap.singularValues` (the distance to the operators of rank at most `i`) are the
singular values `LinearMap.singularValues` of Mathlib (the square roots of the eigenvalues of
`T† T`, in decreasing order).  This is the Eckart–Young–Mirsky theorem in the operator norm.

## Main statements

* `ContinuousLinearMap.singularValues_toLinearMap` (`sorry`): the two agree.

## References

* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press, 1987, §2.11.
* C. Eckart, G. Young, *The approximation of one matrix by another of lower rank*,
  Psychometrika 1 (1936).
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The approximation numbers are the singular values in finite dimension** (Eckart–Young–Mirsky):
for `T : E →L[𝕜] F` between finite-dimensional inner product spaces,
`s_i(T) = inf {‖T - A‖ | rank A ≤ i}` is the `i`-th singular value of Mathlib, the `i`-th largest
square root of an eigenvalue of `T† T` (and `0` from `i = dim E` on).  The truncation of the
singular value decomposition to its first `i` terms has rank at most `i` and distance `σ_i` from
`T`; conversely every `A` of rank at most `i` vanishes on a unit vector `v` of the span of the first
`i + 1` right singular vectors, and `‖(T - A) v‖ = ‖T v‖ ≥ σ_i`.  Linear algebra. -/
theorem singularValues_toLinearMap (T : E →L[𝕜] F) (i : ℕ) :
    (T : E →ₗ[𝕜] F).singularValues i = T.singularValues i := by
  sorry

end ContinuousLinearMap
