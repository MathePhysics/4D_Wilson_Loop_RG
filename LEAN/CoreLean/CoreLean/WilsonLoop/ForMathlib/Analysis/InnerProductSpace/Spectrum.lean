module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# Positive definite operators: positive eigenvalues and determinant

A positive invertible operator `A` on a finite-dimensional real inner product space (`A.IsPositive`
and `IsUnit A`) has positive eigenvalues, hence positive determinant.  An operator with
`0 < ⟪x, A x⟫` for all `x ≠ 0` is invertible, and positive if it is symmetric: this is how positive
definite quadratic forms give positive invertible operators.

## Main statements

* `LinearMap.IsPositive.eigenvalues_pos`, `LinearMap.IsPositive.det_pos`.
* `LinearMap.isUnit_of_forall_inner_self_pos`,
  `LinearMap.IsSymmetric.isPositive_of_forall_inner_self_pos`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Positive.lean`, next to
`LinearMap.IsPositive.nonneg_eigenvalues`.
-/

open Module
open scoped RealInnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →ₗ[ℝ] E}

/-- **The eigenvalues of a positive invertible operator are positive.** -/
theorem IsPositive.eigenvalues_pos (hA : A.IsPositive) (hA' : IsUnit A) {n : ℕ}
    (hn : finrank ℝ E = n) (i : Fin n) : 0 < hA.isSymmetric.eigenvalues hn i := by
  refine (hA.nonneg_eigenvalues hn i).lt_of_ne fun h ↦ ?_
  have hv := hA.isSymmetric.apply_eigenvectorBasis hn i
  rw [← h, RCLike.ofReal_zero, zero_smul] at hv
  exact (hA.isSymmetric.eigenvectorBasis hn).orthonormal.ne_zero i
    (((Module.End.isUnit_iff A).1 hA').1 (hv.trans (map_zero A).symm))

/-- **A positive invertible operator has positive determinant**, the product of its
eigenvalues. -/
theorem IsPositive.det_pos (hA : A.IsPositive) (hA' : IsUnit A) : 0 < LinearMap.det A := by
  rw [hA.isSymmetric.det_eq_prod_eigenvalues rfl]
  exact Finset.prod_pos fun i _ ↦ by simpa using hA.eigenvalues_pos hA' rfl i

/-- An operator with `0 < ⟪x, A x⟫` for all `x ≠ 0` is invertible. -/
theorem isUnit_of_forall_inner_self_pos (h : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫) : IsUnit A :=
  (isUnit_iff_ker_eq_bot A).2 <| ker_eq_bot'.2 fun x hx ↦
    by_contra fun hx0 ↦ (h x hx0).ne' (by rw [hx, inner_zero_right])

omit [FiniteDimensional ℝ E] in
/-- A symmetric operator with `0 < ⟪x, A x⟫` for all `x ≠ 0` is positive. -/
theorem IsSymmetric.isPositive_of_forall_inner_self_pos (hA : A.IsSymmetric)
    (h : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫) : A.IsPositive := by
  refine ⟨hA, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simpa [real_inner_comm] using (h x hx).le

end LinearMap
