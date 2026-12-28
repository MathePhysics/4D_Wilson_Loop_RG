module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Positive definite operators: positive eigenvalues and determinant

An operator `A` of a finite-dimensional inner product space over `𝕜 = ℝ` or `ℂ` with
`0 < ⟪x, A x⟫` for all `x ≠ 0` (over `ℂ` in the order `ComplexOrder`) is invertible, and it is
positive if it is symmetric.  A positive invertible operator (`A.IsPositive` and `IsUnit A`) has
positive eigenvalues, hence, over `ℝ`, positive determinant: this is how positive definite
quadratic forms give positive invertible operators.

## Main statements

* `LinearMap.IsPositive.eigenvalues_pos`, `LinearMap.IsPositive.det_pos`.
* `LinearMap.isUnit_of_forall_inner_self_pos`,
  `LinearMap.IsSymmetric.isPositive_of_forall_inner_self_pos`,
  `LinearMap.IsSymmetric.eigenvalues_pos_of_forall_inner_self_pos`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Positive.lean`, next to
`LinearMap.IsPositive.nonneg_eigenvalues`.
-/

@[expose] public section

open Module

namespace LinearMap

section RCLike

open scoped ComplexOrder

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- **An operator with `0 < ⟪x, A x⟫` for all `x ≠ 0` is invertible**, over `𝕜 = ℝ` or `ℂ` (over
`ℂ` in the order `ComplexOrder`, so that `⟪x, A x⟫` is real and positive). -/
theorem isUnit_of_forall_inner_self_pos {A : F →ₗ[𝕜] F}
    (h : ∀ x, x ≠ 0 → 0 < inner 𝕜 x (A x)) : IsUnit A :=
  (isUnit_iff_ker_eq_bot A).2 <| ker_eq_bot'.2 fun x hx ↦
    by_contra fun hx0 ↦ (h x hx0).ne' (by rw [hx, inner_zero_right])

omit [FiniteDimensional 𝕜 F] in
/-- **A symmetric operator with `0 < ⟪x, A x⟫` for all `x ≠ 0` is positive.** -/
theorem IsSymmetric.isPositive_of_forall_inner_self_pos {A : F →ₗ[𝕜] F} (hA : A.IsSymmetric)
    (h : ∀ x, x ≠ 0 → 0 < inner 𝕜 x (A x)) : A.IsPositive := by
  refine (isPositive_iff A).2 ⟨hA, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [hA x x]
    exact (h x hx).le

/-- **The eigenvalues of a positive invertible operator are positive.** -/
theorem IsPositive.eigenvalues_pos {A : F →ₗ[𝕜] F} (hA : A.IsPositive) (hA' : IsUnit A) {n : ℕ}
    (hn : finrank 𝕜 F = n) (i : Fin n) : 0 < hA.isSymmetric.eigenvalues hn i := by
  refine (hA.nonneg_eigenvalues hn i).lt_of_ne fun h ↦ ?_
  have hv := hA.isSymmetric.apply_eigenvectorBasis hn i
  rw [← h, RCLike.ofReal_zero, zero_smul] at hv
  exact (hA.isSymmetric.eigenvectorBasis hn).orthonormal.ne_zero i
    (((Module.End.isUnit_iff A).1 hA').1 (hv.trans (map_zero A).symm))

/-- **The eigenvalues of a positive definite operator are positive**: `0 < ⟪x, A x⟫` for all
`x ≠ 0` (over `ℂ` in the order `ComplexOrder`) gives `0 < λᵢ` (`IsPositive.eigenvalues_pos`). -/
theorem IsSymmetric.eigenvalues_pos_of_forall_inner_self_pos {A : F →ₗ[𝕜] F}
    (hA : A.IsSymmetric) (h : ∀ x, x ≠ 0 → 0 < inner 𝕜 x (A x)) {n : ℕ} (hn : finrank 𝕜 F = n)
    (i : Fin n) : 0 < hA.eigenvalues hn i :=
  (hA.isPositive_of_forall_inner_self_pos h).eigenvalues_pos (isUnit_of_forall_inner_self_pos h)
    hn i

end RCLike

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →ₗ[ℝ] E}

/-- **A positive invertible operator has positive determinant**, the product of its
eigenvalues. -/
theorem IsPositive.det_pos (hA : A.IsPositive) (hA' : IsUnit A) : 0 < LinearMap.det A := by
  rw [hA.isSymmetric.det_eq_prod_eigenvalues rfl]
  exact Finset.prod_pos fun i _ ↦ by simpa using hA.eigenvalues_pos hA' rfl i

end Real

end LinearMap
