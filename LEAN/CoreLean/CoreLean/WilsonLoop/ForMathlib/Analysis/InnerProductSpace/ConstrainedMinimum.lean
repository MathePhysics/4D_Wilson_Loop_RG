module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PositiveInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurComplementOperator
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj

/-!
# The covariance of an average and the minimum under a linear constraint

For an operator `T` of a finite-dimensional inner product space `E` and a linear map `Q : E → F`,
an average, this file defines the operators of `F`

* `LinearMap.averageCovariance T Q = Q T⁻¹ Q^*`, for `T` positive definite the covariance of the
  average `Q A` of the centred Gaussian field `A` of covariance `T⁻¹`;
* `LinearMap.blockFormInverse T Q = (Q T⁻¹ Q^*)⁻¹`, its inverse,

with their symmetry, positivity and scaling.  They are the operators `Q G_1 Q^*` and
`(Q G_1 Q^*)⁻¹` of Core `eq:unit-form`, whose first term is `(Q G_1 Q^*)⁻¹ - 𝖺`, for `G_1 = T⁻¹`,
and `S = Q (h + D Dᵀ)⁻¹ Qᵀ` and `S⁻¹` of the Supplement (`S-prop:exact-decomposition`).
"Covariance" is meant in the sense of probability; it is not the covariance of the averages under
gauge transformations.

For `T` positive definite (`T.IsPositive` and `IsUnit T`) and `Q` onto, over `ℝ`, the minimum of
the form `⟪x, T x⟫` on the affine subspace `Q x = z` is

`min {⟪x, T x⟫ | Q x = z} = ⟪z, (Q T⁻¹ Q^*)⁻¹ z⟫`,

attained at `x = T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹ z` (`LinearMap.constrainedMinimiser`): the method of
Lagrange multipliers.  In Gaussian terms, the minimum is the action of the average.

The inverses are `Ring.inverse` (`x⁻¹ʳ`), which is `0` at a non-invertible operator, so that the
operators are defined without hypotheses.  The operators of the complexifications of real inner
product spaces are `RealForm.averageCovariance` and `RealForm.blockFormInverse`
(`LinearAlgebra/Complex/RealFormBlockFormInverse.lean`).

## Main definitions

* `LinearMap.averageCovariance`, `LinearMap.blockFormInverse`.
* `LinearMap.constrainedMinimiser T Q`: the linear map `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹`.

## Main statements

* `LinearMap.IsPositive.isUnit_averageCovariance`, `LinearMap.IsPositive.isUnit_blockFormInverse`:
  they are invertible for `T` positive definite and `Q` onto.
* `LinearMap.averageCovariance_smul`, `LinearMap.blockFormInverse_smul`,
  `LinearMap.constrainedMinimiser_smul`: the scaling of `T`.
* `LinearMap.IsPositive.isLeast_inner_blockFormInverse`: **the constrained minimum**.

## Implementation notes

The minimum of a merely positive form on the fibres of a surjection is attained at a linear right
inverse (`LinearMap.IsPositive.exists_rightInverse_forall_le`, `SchurDeterminant.lean`); here the
form is positive definite and the minimiser and the minimum are given in closed form, which makes
them amenable to calculus (`analyticAt_inverse`).

A Mathlib candidate, with `Analysis/InnerProductSpace/SchurDeterminant.lean`, for
`Mathlib/Analysis/InnerProductSpace/Positive.lean`.

## References

* Core (`BALABAN_CORE.tex`) `eq:unit-form`; Supplement (`BALABAN_SUPPLEMENT.tex`)
  `S-prop:exact-decomposition` and its proof ("`⟪z, S⁻¹ z⟫ = min {⟪A, Δ_F A⟫ | Q A = z}`"),
  `S-eq:two-brackets`.
-/

@[expose] public section

open Function
open scoped InnerProductSpace RealInnerProductSpace Ring

noncomputable section

namespace LinearMap

section AverageCovariance

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The covariance of an average** `Q T⁻¹ Q^*`: for `T` positive definite, the covariance of
`Q A` for the Gaussian field `A` of covariance `T⁻¹` (Core `eq:unit-form`, `Q G_1 Q^*`; Supplement
`S-eq:two-brackets`). -/
def averageCovariance (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) : F →ₗ[𝕜] F :=
  Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint

/-- **The inverse of the covariance of an average** `(Q T⁻¹ Q^*)⁻¹`, the inverse `(Q G_1 Q^*)⁻¹` in
the first term `(Q G_1 Q^*)⁻¹ - 𝖺` of Core `eq:unit-form`, `G_1 = T⁻¹`
(`LinearMap.averageCovariance`).  For `T` positive definite and `Q` onto it is the form of the
minima of `⟪x, T x⟫` on the fibres of `Q` (`IsPositive.isLeast_inner_blockFormInverse`). -/
def blockFormInverse (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) : F →ₗ[𝕜] F :=
  (T.averageCovariance Q)⁻¹ʳ

variable {T : E →ₗ[𝕜] E}

/-! ### Scaling -/

/-- The covariance of the average for `c T` is `c⁻¹` times that for `T`, `c ≠ 0`. -/
theorem averageCovariance_smul {c : 𝕜} (hc : c ≠ 0) (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    (c • T).averageCovariance Q = c⁻¹ • T.averageCovariance Q := by
  rw [averageCovariance, Ring.inverse_smul hc, smul_comp, comp_smul, averageCovariance]

/-- `(Q T⁻¹ Q^*)⁻¹` for `c T` is `c` times that for `T`, `c ≠ 0`. -/
theorem blockFormInverse_smul {c : 𝕜} (hc : c ≠ 0) (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    (c • T).blockFormInverse Q = c • T.blockFormInverse Q := by
  rw [blockFormInverse, averageCovariance_smul hc, Ring.inverse_smul (inv_ne_zero hc), inv_inv,
    blockFormInverse]

/-! ### Symmetry and positivity -/

/-- The covariance of the average is symmetric if `T` is. -/
theorem IsSymmetric.averageCovariance (hT : T.IsSymmetric) (Q : E →ₗ[𝕜] F) :
    (T.averageCovariance Q).IsSymmetric :=
  hT.ringInverse.conj_adjoint Q

/-- `(Q T⁻¹ Q^*)⁻¹` is symmetric if `T` is. -/
theorem IsSymmetric.blockFormInverse (hT : T.IsSymmetric) (Q : E →ₗ[𝕜] F) :
    (T.blockFormInverse Q).IsSymmetric :=
  (hT.averageCovariance Q).ringInverse

/-- The covariance of the average is positive if `T` is. -/
theorem IsPositive.averageCovariance (hT : T.IsPositive) (Q : E →ₗ[𝕜] F) :
    (T.averageCovariance Q).IsPositive :=
  hT.ringInverse.conj_adjoint Q

/-- `(Q T⁻¹ Q^*)⁻¹` is positive if `T` is. -/
theorem IsPositive.blockFormInverse (hT : T.IsPositive) (Q : E →ₗ[𝕜] F) :
    (T.blockFormInverse Q).IsPositive :=
  (hT.averageCovariance Q).ringInverse

/-- **The covariance of the average is invertible** for `T` positive definite and `Q` onto: it is
positive definite, `⟪z, Q T⁻¹ Q^* z⟫ = ⟪Q^* z, T⁻¹ Q^* z⟫ > 0` for `z ≠ 0`, `Q^*` being
injective. -/
theorem IsPositive.isUnit_averageCovariance (hT : T.IsPositive) (hTu : IsUnit T) {Q : E →ₗ[𝕜] F}
    (hQ : Surjective Q) : IsUnit (T.averageCovariance Q) :=
  isUnit_of_forall_inner_self_pos fun z hz ↦ by
    rw [LinearMap.averageCovariance, comp_apply, comp_apply, ← adjoint_inner_left]
    refine hT.ringInverse.inner_self_pos_of_isUnit hTu.ringInverse fun h ↦ hz ?_
    obtain ⟨x, rfl⟩ := hQ z
    rw [← inner_self_eq_zero (𝕜 := 𝕜), ← adjoint_inner_left, h, inner_zero_left]

/-- **`(Q T⁻¹ Q^*)⁻¹` is invertible** for `T` positive definite and `Q` onto. -/
theorem IsPositive.isUnit_blockFormInverse (hT : T.IsPositive) (hTu : IsUnit T) {Q : E →ₗ[𝕜] F}
    (hQ : Surjective Q) : IsUnit (T.blockFormInverse Q) :=
  (hT.isUnit_averageCovariance hTu hQ).ringInverse

end AverageCovariance

/-! ### The constrained minimum -/

section ConstrainedMinimum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T : E →ₗ[ℝ] E} {Q : E →ₗ[ℝ] F}

/-- **The minimiser of a positive definite form under a linear constraint**,
`T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹ : F → E`: for `T` positive definite and `Q` onto, its value at `z` is the
point of the affine subspace `Q x = z` at which `⟪x, T x⟫` is least
(`IsPositive.isLeast_inner_blockFormInverse`). -/
def constrainedMinimiser (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  T⁻¹ʳ ∘ₗ Q.adjoint ∘ₗ T.blockFormInverse Q

theorem constrainedMinimiser_apply (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F) (z : F) :
    constrainedMinimiser T Q z = T⁻¹ʳ (Q.adjoint (T.blockFormInverse Q z)) :=
  rfl

/-- **The constrained minimiser does not see the scale of the form**: that for `c T` is that for
`T`, `c ≠ 0`. -/
theorem constrainedMinimiser_smul {c : ℝ} (hc : c ≠ 0) (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F) :
    constrainedMinimiser (c • T) Q = constrainedMinimiser T Q := by
  rw [constrainedMinimiser, Ring.inverse_smul hc, blockFormInverse_smul hc, comp_smul, comp_smul,
    smul_comp, smul_smul, mul_inv_cancel₀ hc, one_smul, constrainedMinimiser]

/-- The constrained minimiser is a right inverse of the constraint: `Q (constrainedMinimiser T Q z)
= z`, for `T` positive definite and `Q` onto. -/
theorem IsPositive.comp_constrainedMinimiser (hT : T.IsPositive) (hTu : IsUnit T)
    (hQ : Surjective Q) : Q ∘ₗ constrainedMinimiser T Q = LinearMap.id := by
  rw [constrainedMinimiser, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    LinearMap.comp_assoc Q.adjoint]
  exact Ring.mul_inverse_cancel _ (hT.isUnit_averageCovariance hTu hQ)

/-- **The first-order condition at the constrained minimiser**: `T` maps it to
`Q^* (Q T⁻¹ Q^*)⁻¹`, the Lagrange multiplier `(Q T⁻¹ Q^*)⁻¹ z` pulled back by `Q^*`. -/
theorem self_comp_constrainedMinimiser (hTu : IsUnit T) :
    T ∘ₗ constrainedMinimiser T Q = Q.adjoint ∘ₗ T.blockFormInverse Q := by
  rw [constrainedMinimiser, ← LinearMap.comp_assoc]
  change (T * T⁻¹ʳ) ∘ₗ _ = _
  rw [Ring.mul_inverse_cancel T hTu, Module.End.one_eq_id, LinearMap.id_comp]

/-- **The minimum of a positive definite form under a linear constraint** is the form of
`(Q T⁻¹ Q^*)⁻¹` (`LinearMap.blockFormInverse`): for `T` positive definite and `Q` onto,

`min {⟪x, T x⟫ | Q x = z} = ⟪z, (Q T⁻¹ Q^*)⁻¹ z⟫`,

attained at `A₀ = constrainedMinimiser T Q z`.  At `A₀`, `T A₀ = Q^* (Q T⁻¹ Q^*)⁻¹ z`
(`self_comp_constrainedMinimiser`) is orthogonal to `ker Q`, so that
`⟪x, T x⟫ = ⟪A₀, T A₀⟫ + ⟪x - A₀, T (x - A₀)⟫` on the constraint, and
`⟪A₀, T A₀⟫ = ⟪Q A₀, (Q T⁻¹ Q^*)⁻¹ z⟫`. -/
theorem IsPositive.isLeast_inner_blockFormInverse (hT : T.IsPositive) (hTu : IsUnit T)
    (hQ : Surjective Q) (z : F) :
    IsLeast ((fun x ↦ ⟪x, T x⟫) '' {x | Q x = z}) ⟪z, T.blockFormInverse Q z⟫ := by
  set A₀ := constrainedMinimiser T Q z
  have hQA : Q A₀ = z := LinearMap.congr_fun (hT.comp_constrainedMinimiser hTu hQ) z
  -- `⟪x, T A₀⟫ = ⟪Q x, (Q T⁻¹ Q^*)⁻¹ z⟫`
  have hTA (x : E) : ⟪x, T A₀⟫ = ⟪Q x, T.blockFormInverse Q z⟫ := by
    rw [← adjoint_inner_right, ← comp_apply Q.adjoint, ← self_comp_constrainedMinimiser hTu]
    rfl
  have hA₀ : ⟪A₀, T A₀⟫ = ⟪z, T.blockFormInverse Q z⟫ := by rw [hTA, hQA]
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

end LinearMap
