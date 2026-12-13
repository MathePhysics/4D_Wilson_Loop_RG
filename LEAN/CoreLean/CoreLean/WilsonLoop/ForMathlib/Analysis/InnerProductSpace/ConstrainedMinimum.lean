import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormDet

/-!
# The minimum of a positive definite form under a linear constraint

Let `T` be a positive definite operator of a finite-dimensional real inner product space `E`
(`T.IsPositive` and `IsUnit T`) and `Q : E → F` a surjection.  The minimum of the form `⟪x, T x⟫`
on the affine subspace `Q x = z` is

`min {⟪x, T x⟫ | Q x = z} = ⟪z, (Q T⁻¹ Q^*)⁻¹ z⟫`,

attained at `x = T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹ z` (`LinearMap.constrainedMinimiser`): the method of
Lagrange multipliers.  In Gaussian terms, the image under `Q` of the centred Gaussian with
covariance `T⁻¹` is the centred Gaussian with covariance `Q T⁻¹ Q^*`, and the minimum is its
action.  The inverses are `Ring.inverse` (`x⁻¹ʳ`) in the ring `Module.End ℝ E`, which is `0` at a
non-invertible operator.

The second part collects the determinant identities which turn the minima of the forms of the
Balaban Supplement into closed forms: for an operator `A` and an injective `B`,

* `det (B^* A B) = det (B^* B) det (A|_{ran B})`, `A|_K` the compression (`LinearMap.compress`);
* `det T⁻¹ = (det T)⁻¹`;

and the third, the Schur determinant formula for `E = K ⊕ Kᗮ` by minima on the cosets, is
`LinearMap.IsPositive.det_eq_det_compress_mul_det_of_isLeast` (`SchurDeterminant.lean`).

## Main definitions

* `LinearMap.constrainedMinimiser T Q`: the linear map `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹`.

## Main statements

* `LinearMap.IsPositive.ringInverse`, `LinearMap.IsPositive.inner_self_pos_of_isUnit`: the
  inverse of a positive operator is positive, and a positive invertible operator is positive
  definite (over `RCLike 𝕜`).
* `LinearMap.IsPositive.isUnit_comp_ringInverse_comp_adjoint`: `Q T⁻¹ Q^*` is invertible for `T`
  positive definite and `Q` onto.
* `LinearMap.IsPositive.isLeast_inner_comp_ringInverse_comp_adjoint`: **the constrained minimum**,
  `min {⟪x, T x⟫ | Q x = z} = ⟪z, (Q T⁻¹ Q^*)⁻¹ z⟫`, attained at `constrainedMinimiser T Q z`.
* `LinearMap.det_adjoint_comp_comp_of_injective`: `det (B^* A B) = det (B^* B) det (A|_{ran B})`.
* `LinearMap.det_ringInverse`: `det T⁻¹ = (det T)⁻¹`, for any operator of a finite-dimensional
  vector space.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Positive.lean` (the first part),
`Mathlib/LinearAlgebra/Determinant.lean` (`det_ringInverse`) and
`Mathlib/Analysis/InnerProductSpace/NormDet.lean` (`det_adjoint_comp_comp_of_injective`, next to
`LinearMap.det_adjoint_comp_comp`).  The minimum of a merely positive
form on the fibres of a surjection is attained at a linear right inverse
(`LinearMap.IsPositive.exists_rightInverse_forall_le`, `SchurDeterminant.lean`); here the form is
positive definite and the minimiser and the minimum are given in closed form, which makes them
amenable to calculus (`analyticAt_inverse`).

## References

* Supplement `S-prop:exact-decomposition` (`BALABAN_SUPPLEMENT.tex`), the proof: the form
  `⟪z, S⁻¹ z⟫ = min {⟪A, Δ_F A⟫ | Q A = z}` with `S = Q Δ_F⁻¹ Qᵀ`, the block determinant of
  `S⁻¹` for `Z = ran D̄ ⊕ (ran D̄)^⊥`, and the Schur complement `S-eq:schur-level`.
-/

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

/-- A positive invertible operator is **positive definite**: `0 < ⟪x, T x⟫` for `x ≠ 0`, since
`⟪x, T x⟫ = 0` forces `T x = 0` (`IsPositive.apply_eq_zero_of_inner_self_eq_zero`).  The converse
is `isUnit_of_forall_inner_self_pos`. -/
theorem IsPositive.inner_self_pos_of_isUnit (hT : T.IsPositive) (hTu : IsUnit T) {x : E}
    (hx : x ≠ 0) : 0 < ⟪x, T x⟫_𝕜 :=
  (hT.inner_nonneg_right x).lt_of_ne fun h ↦ hx <|
    ((Module.End.isUnit_iff T).1 hTu).1 <| by
      rw [hT.apply_eq_zero_of_inner_self_eq_zero h.symm, map_zero]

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

end Inverse

/-! ### The constrained minimum -/

section ConstrainedMinimum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T : E →ₗ[ℝ] E} {Q : E →ₗ[ℝ] F}

/-- For `T` positive definite and `Q` onto, **`Q T⁻¹ Q^*` is invertible**: it is positive
definite, `⟪z, Q T⁻¹ Q^* z⟫ = ⟪Q^* z, T⁻¹ Q^* z⟫ > 0` for `z ≠ 0`, `Q^*` being injective. -/
theorem IsPositive.isUnit_comp_ringInverse_comp_adjoint (hT : T.IsPositive) (hTu : IsUnit T)
    (hQ : Surjective Q) : IsUnit (Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint) :=
  isUnit_of_forall_inner_self_pos fun z hz ↦ by
    rw [comp_apply, comp_apply, ← adjoint_inner_left]
    refine hT.ringInverse.inner_self_pos_of_isUnit hTu.ringInverse fun h ↦ hz ?_
    obtain ⟨x, rfl⟩ := hQ z
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_left, h, inner_zero_left]

/-- **The minimiser of a positive definite form under a linear constraint**,
`T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹ : F → E`: for `T` positive definite and `Q` onto, its value at `z` is the
point of the affine subspace `Q x = z` at which `⟪x, T x⟫` is least
(`IsPositive.isLeast_inner_comp_ringInverse_comp_adjoint`). -/
noncomputable def constrainedMinimiser (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  T⁻¹ʳ ∘ₗ Q.adjoint ∘ₗ (Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint)⁻¹ʳ

theorem constrainedMinimiser_apply (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F) (z : F) :
    constrainedMinimiser T Q z = T⁻¹ʳ (Q.adjoint ((Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint)⁻¹ʳ z)) :=
  rfl

/-- The constrained minimiser is a right inverse of the constraint: `Q (constrainedMinimiser T Q z)
= z`, for `T` positive definite and `Q` onto. -/
theorem IsPositive.comp_constrainedMinimiser (hT : T.IsPositive) (hTu : IsUnit T)
    (hQ : Surjective Q) : Q ∘ₗ constrainedMinimiser T Q = LinearMap.id := by
  rw [constrainedMinimiser, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    LinearMap.comp_assoc Q.adjoint]
  exact Ring.mul_inverse_cancel _ (hT.isUnit_comp_ringInverse_comp_adjoint hTu hQ)

/-- **The first-order condition at the constrained minimiser**: `T` maps it to
`Q^* (Q T⁻¹ Q^*)⁻¹`, the Lagrange multiplier `(Q T⁻¹ Q^*)⁻¹ z` pulled back by `Q^*`. -/
theorem self_comp_constrainedMinimiser (hTu : IsUnit T) :
    T ∘ₗ constrainedMinimiser T Q = Q.adjoint ∘ₗ (Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint)⁻¹ʳ := by
  rw [constrainedMinimiser, ← LinearMap.comp_assoc]
  change (T * T⁻¹ʳ) ∘ₗ _ = _
  rw [Ring.mul_inverse_cancel T hTu, Module.End.one_eq_id, LinearMap.id_comp]

/-- **The minimum of a positive definite form under a linear constraint**: for `T` positive
definite and `Q` onto,

`min {⟪x, T x⟫ | Q x = z} = ⟪z, (Q T⁻¹ Q^*)⁻¹ z⟫`,

attained at `A₀ = constrainedMinimiser T Q z`.  At `A₀`, `T A₀ = Q^* (Q T⁻¹ Q^*)⁻¹ z`
(`self_comp_constrainedMinimiser`) is orthogonal to `ker Q`, so that
`⟪x, T x⟫ = ⟪A₀, T A₀⟫ + ⟪x - A₀, T (x - A₀)⟫` on the constraint, and
`⟪A₀, T A₀⟫ = ⟪Q A₀, (Q T⁻¹ Q^*)⁻¹ z⟫`. -/
theorem IsPositive.isLeast_inner_comp_ringInverse_comp_adjoint (hT : T.IsPositive) (hTu : IsUnit T)
    (hQ : Surjective Q) (z : F) :
    IsLeast ((fun x ↦ ⟪x, T x⟫) '' {x | Q x = z}) ⟪z, (Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint)⁻¹ʳ z⟫ := by
  set A₀ := constrainedMinimiser T Q z
  have hQA : Q A₀ = z := LinearMap.congr_fun (hT.comp_constrainedMinimiser hTu hQ) z
  -- `⟪x, T A₀⟫ = ⟪Q x, (Q T⁻¹ Q^*)⁻¹ z⟫`
  have hTA (x : E) : ⟪x, T A₀⟫ = ⟪Q x, (Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint)⁻¹ʳ z⟫ := by
    rw [← adjoint_inner_right, ← comp_apply Q.adjoint, ← self_comp_constrainedMinimiser hTu]
    rfl
  have hA₀ : ⟪A₀, T A₀⟫ = ⟪z, (Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint)⁻¹ʳ z⟫ := by rw [hTA, hQA]
  refine ⟨⟨A₀, hQA, hA₀⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hd : ⟪x - A₀, T A₀⟫ = 0 := by
    rw [hTA, map_sub, show Q x = z from hx, hQA, sub_self, inner_zero_left]
  have hsplit : ⟪x, T x⟫ = ⟪A₀, T A₀⟫ + 2 * ⟪x - A₀, T A₀⟫ + ⟪x - A₀, T (x - A₀)⟫ := by
    have h₁ : ⟪A₀, T (x - A₀)⟫ = ⟪x - A₀, T A₀⟫ := by
      rw [← hT.isSymmetric, real_inner_comm]
    rw [show x = A₀ + (x - A₀) by abel, add_sub_cancel_left, map_add, inner_add_left,
      inner_add_right, inner_add_right, h₁]
    ring
  rw [← hA₀]
  simp only
  rw [hsplit, hd]
  linarith [hT.inner_nonneg_right (x - A₀)]

end ConstrainedMinimum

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
