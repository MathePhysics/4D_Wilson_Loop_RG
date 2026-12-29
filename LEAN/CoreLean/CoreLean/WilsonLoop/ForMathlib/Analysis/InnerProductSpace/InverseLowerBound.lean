module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Lower bounds of a positive operator from upper bounds of its inverse

If the form of the inverse of a positive operator `T` is at most `C ‖x‖²`, the form of `T` is at
least `C⁻¹ ‖x‖²`. The form of `T` at `x - t T⁻¹ x` is `⟪x, T x⟫ - 2 t ‖x‖² + t² ⟪x, T⁻¹ x⟫ ≥ 0`, and
`t = C⁻¹` gives the claim. No dimension or completeness is needed, as only `T T⁻¹ = 1` is used.

## Main statements

* `LinearMap.IsPositive.sq_norm_le_mul_re_inner`: with any right inverse of `T`.
* `LinearMap.IsPositive.sq_norm_le_mul_re_inner_of_ringInverse`: with `Ring.inverse`.

## Implementation notes

A Mathlib candidate for `Mathlib/Analysis/InnerProductSpace/Positive.lean`. For bounded operators of
complex Hilbert spaces it is the antitonicity of the inverse (`CStarAlgebra.inv_le_inv_iff`); the
statement here is for real spaces also.
-/

@[expose] public section

open scoped InnerProductSpace Ring

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {T F : E →ₗ[𝕜] E} {C : ℝ}

/-- **A lower bound of a positive operator from an upper bound of a right inverse**: if `T F = 1`
and `re ⟪x, F x⟫ ≤ C ‖x‖²`, `C > 0`, then `‖x‖² ≤ C re ⟪x, T x⟫`. -/
theorem IsPositive.sq_norm_le_mul_re_inner (hT : T.IsPositive) (hC : 0 < C) {x : E}
    (hF : T (F x) = x) (h : RCLike.re ⟪x, F x⟫_𝕜 ≤ C * ‖x‖ ^ 2) :
    ‖x‖ ^ 2 ≤ C * RCLike.re ⟪x, T x⟫_𝕜 := by
  have h0 := hT.re_inner_nonneg_right (x - ((C⁻¹ : ℝ) : 𝕜) • F x)
  have h1 : RCLike.re ⟪F x, T x⟫_𝕜 = ‖x‖ ^ 2 := by
    rw [← hT.isSymmetric, hF, inner_self_eq_norm_sq]
  rw [map_sub, map_smul, hF, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_ofReal] at h0
  simp only [map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, h1, inner_re_symm (F x) x] at h0
  have h2 : C⁻¹ * (C⁻¹ * RCLike.re ⟪x, F x⟫_𝕜) ≤ C⁻¹ * ‖x‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hC).le
    rwa [inv_mul_le_iff₀ hC]
  exact (inv_mul_le_iff₀ hC).1 (by linarith)

/-- **A lower bound of a positive operator from an upper bound of its inverse**: if `T` is positive
and invertible and `re ⟪x, T⁻¹ x⟫ ≤ C ‖x‖²`, `C > 0`, then `‖x‖² ≤ C re ⟪x, T x⟫`. -/
theorem IsPositive.sq_norm_le_mul_re_inner_of_ringInverse (hT : T.IsPositive) (hu : IsUnit T)
    (hC : 0 < C) {x : E} (h : RCLike.re ⟪x, T⁻¹ʳ x⟫_𝕜 ≤ C * ‖x‖ ^ 2) :
    ‖x‖ ^ 2 ≤ C * RCLike.re ⟪x, T x⟫_𝕜 :=
  hT.sq_norm_le_mul_re_inner hC
    (LinearMap.congr_fun (Ring.mul_inverse_cancel T hu : T * T⁻¹ʳ = 1) x) h

end LinearMap
