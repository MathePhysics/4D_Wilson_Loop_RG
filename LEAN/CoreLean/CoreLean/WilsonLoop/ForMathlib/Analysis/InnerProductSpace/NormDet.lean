module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# Determinants of adjoints, and the Gram operators `T T^*` and `T^* T`

For a linear map `T : E →ₗ[ℝ] F` of finite-dimensional real inner product spaces, `T T^*` is a
positive operator on `F` with `⟪y, T T^* y⟫ = ‖T^* y‖²`; it is invertible, with `det(T T^*) > 0`,
exactly when `T` is surjective.  Its determinant is the square of Mathlib's norm determinant of
`T^*`: `√det(T T^*) = ‖T^*‖_{det}` (`LinearMap.normDet`).  The factor `det(T T^*)^{-1/2}` is the
normalisation of the δ-function `δ(Tx − y)` on inner product spaces
(`LinearMap.fiberIntegral_eq_inv_sqrt_det_smul_integral`).

The determinant of the adjoint of an operator is the conjugate of its determinant, and a
congruence `Φ^* A Φ` by an isomorphism multiplies the determinant by that of the Gram operator
`Φ^* Φ`.

## Main statements

* `LinearMap.det_adjoint`: `det A^* = conj (det A)`.
* `LinearMap.det_adjoint_comp_comp`: the determinant of a congruence `Φ^* A Φ` by an isomorphism
  `Φ` of inner product spaces is `det (Φ^* Φ) det A`.
* `LinearMap.injective_adjoint_iff`, `LinearMap.surjective_adjoint_iff`,
  `LinearMap.bijective_adjoint_iff`: `Sᵀ` is injective, surjective or bijective exactly when `S`
  is surjective, injective or bijective.
* `LinearMap.exists_adjoint_apply_add_apply_eq_zero`: the normal equations `B^* (x + B v) = 0` of
  the projection of `-x` onto `ran B` are solvable.
* `LinearMap.apply_norm_sq_eq_inner_adjoint_right`: `‖A x‖² = re ⟪x, A^* A x⟫`.
* `LinearMap.inner_self_comp_adjoint_pos`, `LinearMap.isUnit_self_comp_adjoint`,
  `LinearMap.det_self_comp_adjoint_pos`: for `T` surjective, `T T^*` is positive definite,
  invertible, and has positive determinant; `LinearMap.isUnit_adjoint_comp_self_iff`,
  `LinearMap.det_adjoint_comp_self_pos_iff`: `T^* T` is invertible, and has positive determinant,
  exactly when `T` is injective.
* `LinearMap.sqrt_det_comp_adjoint`: `√det(T T^*) = T^*.normDet`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/NormDet.lean`.
-/

open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace LinearMap

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The determinant of the adjoint** is the conjugate of the determinant. -/
@[simp]
theorem det_adjoint (A : E →ₗ[𝕜] E) : LinearMap.det A.adjoint = conj (LinearMap.det A) := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [← det_toMatrix b.toBasis, ← det_toMatrix b.toBasis, toMatrix_adjoint,
    Matrix.det_conjTranspose]
  rfl

/-- **The determinant of a congruence**: for an isomorphism `Φ : E ≃ F` of inner product spaces
and an operator `A` of `F`, `det (Φ^* A Φ) = det (Φ^* Φ) det A`. -/
theorem det_adjoint_comp_comp (Φ : E ≃ₗ[𝕜] F) (A : F →ₗ[𝕜] F) :
    LinearMap.det ((Φ : E →ₗ[𝕜] F).adjoint ∘ₗ A ∘ₗ Φ) =
      LinearMap.det ((Φ : E →ₗ[𝕜] F).adjoint ∘ₗ Φ) * LinearMap.det A := by
  have : (Φ : E →ₗ[𝕜] F).adjoint ∘ₗ A ∘ₗ Φ = ((Φ : E →ₗ[𝕜] F).adjoint ∘ₗ Φ) ∘ₗ
      ((Φ.symm : F →ₗ[𝕜] E) ∘ₗ A ∘ₗ (Φ.symm.symm : E →ₗ[𝕜] F)) := by
    ext x
    simp
  rw [this, det_comp, det_conj]

/-- **The normal equations are solvable**: for every `x` there is a `v` with `B^* (x + B v) = 0`,
that is, `x + B v ⊥ ran B`, since `-B^* x ∈ ran B^* = ran (B^* B)`
(`LinearMap.range_adjoint_comp_self`).  No injectivity of `B` is needed. -/
theorem exists_adjoint_apply_add_apply_eq_zero (B : E →ₗ[𝕜] F) (x : F) :
    ∃ v, B.adjoint (x + B v) = 0 := by
  obtain ⟨v, hv⟩ : -B.adjoint x ∈ range (B.adjoint ∘ₗ B) := by
    rw [range_adjoint_comp_self]
    exact neg_mem (mem_range_self _ x)
  refine ⟨v, ?_⟩
  rw [map_add, ← comp_apply B.adjoint B, hv, add_neg_cancel]

/-- **For `B` injective, `B^* B` is invertible**: it is injective
(`LinearMap.adjoint_comp_self_injective_iff`), in finite dimension. -/
theorem isUnit_adjoint_comp_self {B : E →ₗ[𝕜] F} (hB : Function.Injective B) :
    IsUnit (B.adjoint ∘ₗ B) :=
  (Module.End.isUnit_iff _).2 ⟨(adjoint_comp_self_injective_iff B).2 hB,
    LinearMap.surjective_of_injective ((adjoint_comp_self_injective_iff B).2 hB)⟩

/-- **`Sᵀ` is injective exactly when `S` is surjective**: `ker Sᵀ = (ran S)ᗮ`
(`LinearMap.orthogonal_range`). -/
theorem injective_adjoint_iff {S : E →ₗ[𝕜] F} :
    Function.Injective S.adjoint ↔ Function.Surjective S := by
  rw [← ker_eq_bot, ← orthogonal_range, Submodule.orthogonal_eq_bot_iff, range_eq_top]

/-- **`Sᵀ` is surjective exactly when `S` is injective**. -/
theorem surjective_adjoint_iff {S : E →ₗ[𝕜] F} :
    Function.Surjective S.adjoint ↔ Function.Injective S := by
  rw [← injective_adjoint_iff, adjoint_adjoint]

/-- **`Sᵀ` is bijective exactly when `S` is.** -/
theorem bijective_adjoint_iff {S : E →ₗ[𝕜] F} :
    Function.Bijective S.adjoint ↔ Function.Bijective S := by
  rw [Function.Bijective, Function.Bijective, injective_adjoint_iff, surjective_adjoint_iff,
    and_comm]

end RCLike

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
theorem inner_self_comp_adjoint_pos (hT : Function.Surjective T) {y : F} (hy : y ≠ 0) :
    0 < ⟪y, (T ∘ₗ T.adjoint) y⟫ := by
  rw [show ⟪y, (T ∘ₗ T.adjoint) y⟫ = ‖T.adjoint y‖ ^ 2 by
    simpa [adjoint_adjoint] using (T.adjoint.apply_norm_sq_eq_inner_adjoint_right y).symm]
  refine pow_pos (norm_pos_iff.2 fun h ↦ hy ?_) 2
  obtain ⟨x, rfl⟩ := hT y
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_left, h, inner_zero_left]

/-- **For `T` surjective, `T T^*` is invertible.** -/
theorem isUnit_self_comp_adjoint (hT : Function.Surjective T) : IsUnit (T ∘ₗ T.adjoint) :=
  isUnit_of_forall_inner_self_pos fun _ ↦ inner_self_comp_adjoint_pos hT

/-- **`det(T T^*) > 0`** for `T` surjective. -/
theorem det_self_comp_adjoint_pos (hT : Function.Surjective T) :
    0 < LinearMap.det (T ∘ₗ T.adjoint) :=
  (isPositive_self_comp_adjoint T).det_pos (isUnit_self_comp_adjoint hT)

/-- **`det(T^* T) > 0`** for `T` injective. -/
theorem det_adjoint_comp_self_pos (hT : Function.Injective T) :
    0 < LinearMap.det (T.adjoint ∘ₗ T) :=
  (isPositive_adjoint_comp_self T).det_pos (isUnit_adjoint_comp_self hT)

/-- **`T^* T` is invertible exactly when `T` is injective.** -/
theorem isUnit_adjoint_comp_self_iff : IsUnit (T.adjoint ∘ₗ T) ↔ Function.Injective T := by
  refine ⟨fun h ↦ ?_, isUnit_adjoint_comp_self⟩
  rw [Module.End.isUnit_iff, coe_comp] at h
  exact h.1.of_comp

/-- **`det(T^* T) > 0` exactly when `T` is injective**; otherwise `det(T^* T) = 0`. -/
theorem det_adjoint_comp_self_pos_iff :
    0 < LinearMap.det (T.adjoint ∘ₗ T) ↔ Function.Injective T :=
  ⟨fun h ↦ isUnit_adjoint_comp_self_iff.1 ((isUnit_iff_isUnit_det _).2 h.ne'.isUnit),
    det_adjoint_comp_self_pos⟩

/-- **`√det(T T^*)` is the norm determinant of `T^*`.** -/
theorem sqrt_det_comp_adjoint (T : E →ₗ[ℝ] F) :
    √(LinearMap.det (T ∘ₗ T.adjoint)) = T.adjoint.normDet := by
  have h := T.adjoint.normDet_sq
  rw [adjoint_adjoint] at h
  rw [← h, RCLike.ofReal_real_eq_id, id_eq, Real.sqrt_sq (normDet_nonneg _)]

end LinearMap
