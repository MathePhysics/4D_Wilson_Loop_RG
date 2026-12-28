module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SingularValueBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SingularValueEstimates
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Basis.Flag

/-!
# Approximation numbers in finite dimension

Between finite-dimensional inner product spaces, the approximation numbers
`ContinuousLinearMap.singularValues` (the distance to the operators of rank at most `i`) are the
singular values `LinearMap.singularValues` of Mathlib (the square roots of the eigenvalues of
`T† T`, in decreasing order).  This is the Eckart–Young–Mirsky theorem in the operator norm.

## Main statements

* `ContinuousLinearMap.singularValues_toLinearMap` identifies the two sequences term by term.

## References

* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press, 1987, §2.11.
* C. Eckart, G. Young, *The approximation of one matrix by another of lower rank*,
  Psychometrika 1 (1936).
-/

@[expose] public section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The approximation numbers are the singular values in finite dimension** (Eckart–Young–Mirsky):
for `T : E →L[𝕜] F` between finite-dimensional inner product spaces,
`s_i(T) = inf {‖T - A‖ | rank A ≤ i}` is the `i`-th singular value of Mathlib, the `i`-th largest
square root of an eigenvalue of `T† T` (and `0` from `i = dim E` on).

For `i < rank T`, projecting onto the first `i` right singular vectors before applying `T`
gives an approximant of rank at most `i` with error at most `σᵢ`. Conversely, every map of
rank at most `i` vanishes on a unit vector `v` in the span of the first `i + 1` right singular
vectors, where `‖T v‖ ≥ σᵢ`. For `rank T ≤ i`, take `T` itself as the approximant. -/
theorem singularValues_toLinearMap (T : E →L[𝕜] F) (i : ℕ) :
    (T : E →ₗ[𝕜] F).singularValues i = T.singularValues i := by
  let L := T.toLinearMap
  rcases lt_or_ge i (Module.finrank 𝕜 L.range) with hi | hi
  · let j : Fin (Module.finrank 𝕜 E) := ⟨i, hi.trans_le L.finrank_range_le⟩
    let b := (L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).toBasis
    let σ : ℝ≥0 := ⟨L.singularValues i, L.singularValues_nonneg i⟩
    change (σ : ℝ) = (T.singularValues i : ℝ)
    apply NNReal.coe_inj.mpr
    apply le_antisymm
    · refine T.le_singularValues_of_lt_rank (S := b.flag j.succ) ?_
        (fun _ hx ↦ L.singularValues_mul_le_norm_apply rfl j hx)
      rw [← Module.finrank_eq_rank, b.finrank_flag, Nat.cast_lt]
      exact Nat.lt_succ_self i
    · refine T.singularValues_le_of_bound_orthogonal (S := b.flag j.castSucc) ?_
        (fun _ hx ↦ L.norm_apply_le_singularValues_mul rfl j hx)
      rw [← Module.finrank_eq_rank, b.finrank_flag]
      exact le_rfl
  · have hr : L.rank ≤ i := by
      change Module.rank 𝕜 L.range ≤ i
      rwa [← Module.finrank_eq_rank, Nat.cast_le]
    rw [L.singularValues_eq_zero_iff_le_finrank_range.mpr hi, eq_comm, NNReal.coe_eq_zero]
    exact le_antisymm (by simpa using T.singularValues_le_of_rank_le (A := T) hr) zero_le

end ContinuousLinearMap
