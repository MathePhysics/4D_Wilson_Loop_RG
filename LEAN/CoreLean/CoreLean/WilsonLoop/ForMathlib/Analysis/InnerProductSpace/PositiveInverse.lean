module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormDet

/-!
# The inverse and the determinants of a positive operator

Let `T` be a positive operator of a finite-dimensional inner product space over `RCLike 𝕜`.  Its
inverse is positive, `Ring.inverse` (`x⁻¹ʳ`) being `0` at a non-invertible operator, and the
operators `D^* M D + P` with `M` positive definite and `P` positive are invertible where the
kernels of `D` and `P` meet only in `0`.  The file also has the determinant identities which turn
the minima of the forms of the Balaban Supplement into closed forms: for an operator `A` and an
injective `B`,

* `det (B^* A B) = det (B^* B) det (A|_{ran B})`, `A|_K` the compression (`LinearMap.compress`);
* `det T⁻¹ = (det T)⁻¹`.

The minimum of a positive definite form under a linear constraint is in `ConstrainedMinimum.lean`,
and the Schur determinant formula for `E = K ⊕ Kᗮ` by minima on the cosets is
`LinearMap.IsPositive.det_eq_det_compress_mul_det_of_isLeast` (`SchurDeterminant.lean`).

## Main statements

* `LinearMap.IsPositive.ringInverse`: the inverse of a positive operator is positive.
* `LinearMap.IsPositive.mul_norm_sq_le_re_inner_ringInverse`: an upper bound of the form of an
  invertible positive operator is a lower bound of the form of its inverse.
* `LinearMap.IsPositive.isUnit_adjoint_comp_comp_add`,
  `LinearMap.IsPositive.isUnit_adjoint_comp_add`: `D^* M D + P` is invertible for `M` positive
  definite, `P` positive and `ker D ⊓ ker P = 0`.
* `LinearMap.det_adjoint_comp_comp_of_injective`: `det (B^* A B) = det (B^* B) det (A|_{ran B})`.
* `LinearMap.det_ringInverse`: `det T⁻¹ = (det T)⁻¹`, for any operator of a finite-dimensional
  vector space.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Positive.lean` (the first part),
`Mathlib/LinearAlgebra/Determinant.lean` (`det_ringInverse`) and
`Mathlib/Analysis/InnerProductSpace/NormDet.lean` (`det_adjoint_comp_comp_of_injective`, next to
`LinearMap.det_adjoint_comp_comp`).

## References

* Supplement `S-prop:exact-decomposition` (`BALABAN_SUPPLEMENT.tex`), the proof: the block
  determinant of `S⁻¹` for `Z = ran D̄ ⊕ (ran D̄)^⊥`.
-/

@[expose] public section

open Function Module Submodule
open scoped InnerProductSpace RealInnerProductSpace Ring ComplexOrder

namespace LinearMap

/-! ### The determinant of the inverse -/

section Field

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- **The determinant of the inverse** of an operator of a finite-dimensional vector space is the
inverse of its determinant, `Ring.inverse` being `0` at a non-invertible operator, whose
determinant is `0` (the space is then nonzero). -/
theorem det_ringInverse (f : M →ₗ[K] M) : LinearMap.det f⁻¹ʳ = (LinearMap.det f)⁻¹ := by
  by_cases hf : IsUnit f
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, Ring.mul_inverse_cancel f hf, map_one]
  · have hdet : LinearMap.det f = 0 := by
      by_contra h
      exact hf ((LinearMap.isUnit_iff_isUnit_det f).2 (Ne.isUnit h))
    have hM : finrank K M ≠ 0 := fun h ↦ by
      have := finrank_zero_iff.1 h
      exact hf ⟨1, Subsingleton.elim _ _⟩
    rw [Ring.inverse_non_unit f hf, hdet, inv_zero, LinearMap.det_zero, zero_pow hM]

end Field

/-! ### The inverse of a positive operator -/

section Inverse

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {T : E →ₗ[𝕜] E}

/-- **The inverse of a positive operator is positive** (`Ring.inverse`, which is `0` at a
non-invertible operator): for an invertible `T` it is Mathlib's
`LinearMap.IsPositive.toLinearMap_symm` for the linear equivalence of the unit. -/
theorem IsPositive.ringInverse (hT : T.IsPositive) : T⁻¹ʳ.IsPositive := by
  by_cases hu : IsUnit T
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact LinearMap.IsPositive.toLinearMap_symm (T := GeneralLinearGroup.toLinearEquiv u) hT
  · rw [Ring.inverse_non_unit T hu]
    exact isPositive_zero

/-- **An upper bound of a positive form is a lower bound of the inverse form**: if `c T ≤ 1` as
forms and `T` is invertible, then `c ≤ T⁻¹`, by completing the square at `T⁻¹ y - c y`.  The
order-theoretic counterpart for two strictly positive elements of a C⋆-algebra is
`CStarAlgebra.inv_le_inv`; here the space need not be complete. -/
theorem IsPositive.mul_norm_sq_le_re_inner_ringInverse (hT : T.IsPositive) (hu : IsUnit T)
    {c : ℝ} (h : ∀ x, c * RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖x‖ ^ 2) (y : E) :
    c * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, T⁻¹ʳ y⟫_𝕜 := by
  obtain hc | hc := le_total c 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)).trans
      (hT.ringInverse.re_inner_nonneg_right y)
  have hy : T (T⁻¹ʳ y) = y := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have hp := hT.re_inner_nonneg_right (T⁻¹ʳ y - (c : 𝕜) • y)
  have he : ⟪T⁻¹ʳ y, T y⟫_𝕜 = ⟪y, y⟫_𝕜 := by rw [← hT.isSymmetric, hy]
  rw [map_sub, hy, map_smul, inner_sub_left, inner_sub_right, inner_smul_real_right,
    he, inner_smul_real_left, inner_sub_right, inner_smul_real_right] at hp
  simp only [map_sub, RCLike.smul_re, ← norm_sq_eq_re_inner] at hp
  rw [inner_re_symm]
  linarith [mul_le_mul_of_nonneg_left (h y) hc]

end Inverse

/-! ### Invertibility of positive definite operators -/

section PositiveDefinite

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {T : E →ₗ[𝕜] E} {Q : E →ₗ[𝕜] F}

/-- For `M` positive definite and `P` positive, **`D^* M D + P` is invertible** where the kernels
of `D` and `P` meet only in `0`: `⟪x, (D^* M D + P) x⟫ = ⟪D x, M D x⟫ + ⟪x, P x⟫`, the first term
positive unless `D x = 0`, the second unless `P x = 0`.  This is the ghost operator `Dᵀ M D + P₀`
of a gauge-fixed Gaussian, `P₀` a projection onto the constant gauge transformations. -/
theorem IsPositive.isUnit_adjoint_comp_comp_add {M : F →ₗ[𝕜] F} {P : E →ₗ[𝕜] E} {D : E →ₗ[𝕜] F}
    (hM : M.IsPositive) (hMu : IsUnit M) (hP : P.IsPositive)
    (hDP : ∀ x, D x = 0 → P x = 0 → x = 0) : IsUnit (D.adjoint ∘ₗ M ∘ₗ D + P) :=
  isUnit_of_forall_inner_self_pos fun x hx ↦ by
    rw [LinearMap.add_apply, inner_add_right, comp_apply, comp_apply, adjoint_inner_right]
    by_cases hD : D x = 0
    · rw [hD, inner_zero_left, zero_add]
      exact (hP.inner_nonneg_right x).lt_of_ne fun h0 ↦
        hx (hDP x hD (hP.apply_eq_zero_of_inner_self_eq_zero h0.symm))
    · exact add_pos_of_pos_of_nonneg (hM.inner_self_pos_of_isUnit hMu hD)
        (hP.inner_nonneg_right x)

/-- For `P` positive, **`D^* D + P` is invertible** where the kernels of `D` and `P` meet only in
`0` (`IsPositive.isUnit_adjoint_comp_comp_add` with `M = 1`). -/
theorem IsPositive.isUnit_adjoint_comp_add {P : E →ₗ[𝕜] E} {D : E →ₗ[𝕜] F} (hP : P.IsPositive)
    (hDP : ∀ x, D x = 0 → P x = 0 → x = 0) : IsUnit (D.adjoint ∘ₗ D + P) := by
  simpa [Module.End.one_eq_id] using
    isPositive_one.isUnit_adjoint_comp_comp_add isUnit_one hP hDP

end PositiveDefinite

/-! ### Determinants of blocks -/

section Determinant

variable {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **The determinant of a form pulled back by an injective map**:
`det (B^* A B) = det (B^* B) det (A|_{ran B})`, with `A|_{ran B}` the compression of `A` to the
range of `B`.  Through the isomorphism `Φ : V ≃ ran B` induced by `B`, `B^* A B` is the congruence
`Φ^* A|_{ran B} Φ` and `B^* B = Φ^* Φ` (`det_adjoint_comp_comp`). -/
theorem det_adjoint_comp_comp_of_injective (A : E →ₗ[𝕜] E) {B : V →ₗ[𝕜] E}
    (hB : Injective B) :
    LinearMap.det (B.adjoint ∘ₗ A ∘ₗ B) =
      LinearMap.det (B.adjoint ∘ₗ B) * LinearMap.det (A.compress (range B)) := by
  set Φ := LinearEquiv.ofInjective B hB
  have hΦ (v : V) : ((Φ v : range B) : E) = B v := rfl
  have hA : (Φ : V →ₗ[𝕜] range B).adjoint ∘ₗ A.compress (range B) ∘ₗ Φ =
      B.adjoint ∘ₗ A ∘ₗ B := by
    refine LinearMap.ext fun v ↦ ext_inner_left 𝕜 fun v' ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_right, inner_compress, comp_apply, comp_apply,
      adjoint_inner_right]
    rfl
  have hB' : (Φ : V →ₗ[𝕜] range B).adjoint ∘ₗ Φ = B.adjoint ∘ₗ B := by
    refine LinearMap.ext fun v ↦ ext_inner_left 𝕜 fun v' ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_right, adjoint_inner_right]
    rfl
  rw [← hA, det_adjoint_comp_comp, hB']

end Determinant

end LinearMap
