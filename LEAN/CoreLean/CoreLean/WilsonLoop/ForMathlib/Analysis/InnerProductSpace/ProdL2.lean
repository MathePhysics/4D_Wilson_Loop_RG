module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Bound
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The pair of two maps into the `ℓ²` product

For maps `A : E → F₁` and `B : E → F₂` of inner product spaces, `A.prodL2 B : x ↦ (A x, B x)` is the
map into the product `WithLp 2 (F₁ × F₂)` with its inner product. A form which is a sum of squares
is the square of one map, `‖(A.prodL2 B) x‖² = ‖A x‖² + ‖B x‖²` and
`(A.prodL2 B)^* (A.prodL2 B) = A^* A + B^* B`, and the bounds of the pseudo-inverse of a coercive
map apply to it.

## Main definitions

* `ContinuousLinearMap.inlL2`, `ContinuousLinearMap.inrL2`: the two inclusions.
* `ContinuousLinearMap.prodL2`: the pair.

## Main statements

* `ContinuousLinearMap.norm_sq_prodL2_apply`, `ContinuousLinearMap.adjoint_prodL2_comp_prodL2`.
* `HasFDerivBound.prodL2`: the derivative of a pair of families.
-/

@[expose] public section

noncomputable section

variable {𝕜 E F₁ F₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]

namespace ContinuousLinearMap

variable (𝕜 F₁ F₂) in
/-- The inclusion of the first factor in the `ℓ²` product. -/
def inlL2 : F₁ →L[𝕜] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂).symm.toContinuousLinearMap ∘L .inl 𝕜 F₁ F₂

variable (𝕜 F₁ F₂) in
/-- The inclusion of the second factor in the `ℓ²` product. -/
def inrL2 : F₂ →L[𝕜] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂).symm.toContinuousLinearMap ∘L .inr 𝕜 F₁ F₂

theorem inlL2_apply (x : F₁) : inlL2 𝕜 F₁ F₂ x = WithLp.toLp 2 (x, 0) :=
  rfl

theorem inrL2_apply (x : F₂) : inrL2 𝕜 F₁ F₂ x = WithLp.toLp 2 (0, x) :=
  rfl

theorem norm_inlL2_le : ‖inlL2 𝕜 F₁ F₂‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ le_of_sq_le_sq
    (by simp [inlL2_apply]) (by positivity)

theorem norm_inrL2_le : ‖inrL2 𝕜 F₁ F₂‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ le_of_sq_le_sq
    (by simp [inrL2_apply]) (by positivity)

/-- **The pair `x ↦ (A x, B x)` of two maps** into the `ℓ²` product. -/
def prodL2 (A : E →L[𝕜] F₁) (B : E →L[𝕜] F₂) : E →L[𝕜] WithLp 2 (F₁ × F₂) :=
  inlL2 𝕜 F₁ F₂ ∘L A + inrL2 𝕜 F₁ F₂ ∘L B

variable (A : E →L[𝕜] F₁) (B : E →L[𝕜] F₂)

theorem prodL2_apply (x : E) : A.prodL2 B x = WithLp.toLp 2 (A x, B x) := by
  simp [prodL2, inlL2_apply, inrL2_apply, ← WithLp.toLp_add]

theorem norm_sq_prodL2_apply (x : E) : ‖A.prodL2 B x‖ ^ 2 = ‖A x‖ ^ 2 + ‖B x‖ ^ 2 := by
  rw [prodL2_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

variable [CompleteSpace E] [CompleteSpace F₁] [CompleteSpace F₂]

/-- `(A, B)^* (y, 0) = A^* y`. -/
theorem adjoint_prodL2_comp_inlL2 : adjoint (A.prodL2 B) ∘L inlL2 𝕜 F₁ F₂ = adjoint A :=
  (eq_adjoint_iff _ _).2 fun y x ↦ by
    rw [comp_apply, adjoint_inner_left, prodL2_apply, inlL2_apply]
    simp [WithLp.prod_inner_apply]

/-- `(A, B)^* (0, y) = B^* y`. -/
theorem adjoint_prodL2_comp_inrL2 : adjoint (A.prodL2 B) ∘L inrL2 𝕜 F₁ F₂ = adjoint B :=
  (eq_adjoint_iff _ _).2 fun y x ↦ by
    rw [comp_apply, adjoint_inner_left, prodL2_apply, inrL2_apply]
    simp [WithLp.prod_inner_apply]

/-- The first component of the pair. -/
theorem adjoint_inlL2_comp_prodL2 : adjoint (inlL2 𝕜 F₁ F₂) ∘L A.prodL2 B = A := by
  rw [← adjoint_adjoint (A.prodL2 B), ← adjoint_comp, adjoint_prodL2_comp_inlL2, adjoint_adjoint]

/-- The second component of the pair. -/
theorem adjoint_inrL2_comp_prodL2 : adjoint (inrL2 𝕜 F₁ F₂) ∘L A.prodL2 B = B := by
  rw [← adjoint_adjoint (A.prodL2 B), ← adjoint_comp, adjoint_prodL2_comp_inrL2, adjoint_adjoint]

theorem norm_adjoint_inlL2_le : ‖adjoint (inlL2 𝕜 F₁ F₂)‖ ≤ 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans_le norm_inlL2_le

theorem norm_adjoint_inrL2_le : ‖adjoint (inrL2 𝕜 F₁ F₂)‖ ≤ 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans_le norm_inrL2_le

/-- **`(A, B)^* (A, B) = A^* A + B^* B`.** -/
theorem adjoint_prodL2_comp_prodL2 :
    adjoint (A.prodL2 B) ∘L A.prodL2 B = adjoint A ∘L A + adjoint B ∘L B := by
  conv_lhs => rw [prodL2.eq_def A B, comp_add, ← comp_assoc, ← comp_assoc]
  rw [← prodL2, adjoint_prodL2_comp_inlL2, adjoint_prodL2_comp_inrL2]

end ContinuousLinearMap

/-- The derivative of a pair of families is at most the sum of those of the two. -/
theorem HasFDerivBound.prodL2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℝ F₁] [IsScalarTower ℝ 𝕜 F₁] [NormedSpace ℝ F₂] [IsScalarTower ℝ 𝕜 F₂]
    {A : V → E →L[𝕜] F₁} {B : V → E →L[𝕜] F₂} {K K' : ℝ} {x : V} (hA : HasFDerivBound A K x)
    (hB : HasFDerivBound B K' x) :
    HasFDerivBound (fun y ↦ (A y).prodL2 (B y)) (K + K') x := by
  have h₁ : HasFDerivBound (fun y ↦ ContinuousLinearMap.inlL2 𝕜 F₁ F₂ ∘L A y)
      (1 * K + 0 * ‖A x‖) x :=
    (HasFDerivBound.const _ x).clm_comp hA ContinuousLinearMap.norm_inlL2_le le_rfl
  have h₂ : HasFDerivBound (fun y ↦ ContinuousLinearMap.inrL2 𝕜 F₁ F₂ ∘L B y)
      (1 * K' + 0 * ‖B x‖) x :=
    (HasFDerivBound.const _ x).clm_comp hB ContinuousLinearMap.norm_inrL2_le le_rfl
  exact (h₁.add h₂).mono (by simp)
