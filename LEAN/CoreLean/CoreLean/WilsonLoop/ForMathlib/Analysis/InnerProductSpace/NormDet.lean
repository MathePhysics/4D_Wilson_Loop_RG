import Mathlib.Analysis.InnerProductSpace.NormDet
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The Gram operator `T T^*` of a surjection

For a linear map `T : E →ₗ[ℝ] F` of finite-dimensional real inner product spaces, `T T^*` is a
positive operator on `F` with `⟪y, T T^* y⟫ = ‖T^* y‖²`; it is invertible, with `det(T T^*) > 0`,
exactly when `T` is surjective.  Its determinant is the square of Mathlib's norm determinant of
`T^*`: `√det(T T^*) = ‖T^*‖_{det}` (`LinearMap.normDet`).  The factor `det(T T^*)^{-1/2}` is the
normalisation of the δ-function `δ(Tx − y)` on inner product spaces
(`LinearMap.fiberIntegral_eq_inv_sqrt_det_smul_integral`).

## Main statements

* `LinearMap.apply_norm_sq_eq_inner_adjoint_right`: `‖A x‖² = re ⟪x, A^* A x⟫`.
* `LinearMap.inner_comp_adjoint_pos`, `LinearMap.isUnit_comp_adjoint`,
  `LinearMap.det_comp_adjoint_pos`: for `T` surjective, `T T^*` is positive definite, invertible,
  and has positive determinant.
* `LinearMap.sqrt_det_comp_adjoint`: `√det(T T^*) = T^*.normDet`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/NormDet.lean`.
-/

open scoped RealInnerProductSpace

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {T : E →ₗ[ℝ] F}

/-- `‖A x‖² = re ⟪x, A^* A x⟫`; the version for linear maps of
`ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right`. -/
theorem apply_norm_sq_eq_inner_adjoint_right {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (A : E →ₗ[𝕜] F) (x : E) :
    ‖A x‖ ^ 2 = RCLike.re (inner 𝕜 x ((A.adjoint ∘ₗ A) x)) := by
  rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq]

/-- **For `T` surjective, `T T^*` is positive definite.** -/
theorem inner_comp_adjoint_pos (hT : Function.Surjective T) {y : F} (hy : y ≠ 0) :
    0 < ⟪y, (T ∘ₗ T.adjoint) y⟫ := by
  rw [show ⟪y, (T ∘ₗ T.adjoint) y⟫ = ‖T.adjoint y‖ ^ 2 by
    simpa [adjoint_adjoint] using (T.adjoint.apply_norm_sq_eq_inner_adjoint_right y).symm]
  refine pow_pos (norm_pos_iff.2 fun h ↦ hy ?_) 2
  obtain ⟨x, rfl⟩ := hT y
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_left, h, inner_zero_left]

/-- **For `T` surjective, `T T^*` is invertible.** -/
theorem isUnit_comp_adjoint (hT : Function.Surjective T) : IsUnit (T ∘ₗ T.adjoint) :=
  isUnit_of_forall_inner_self_pos fun _ ↦ inner_comp_adjoint_pos hT

/-- **`det(T T^*) > 0`** for `T` surjective. -/
theorem det_comp_adjoint_pos (hT : Function.Surjective T) : 0 < LinearMap.det (T ∘ₗ T.adjoint) :=
  (isPositive_self_comp_adjoint T).det_pos (isUnit_comp_adjoint hT)

/-- **`√det(T T^*)` is the norm determinant of `T^*`.** -/
theorem sqrt_det_comp_adjoint (T : E →ₗ[ℝ] F) :
    √(LinearMap.det (T ∘ₗ T.adjoint)) = T.adjoint.normDet := by
  have h := T.adjoint.normDet_sq
  rw [adjoint_adjoint] at h
  rw [← h, RCLike.ofReal_real_eq_id, id_eq, Real.sqrt_sq (normDet_nonneg _)]

end LinearMap
