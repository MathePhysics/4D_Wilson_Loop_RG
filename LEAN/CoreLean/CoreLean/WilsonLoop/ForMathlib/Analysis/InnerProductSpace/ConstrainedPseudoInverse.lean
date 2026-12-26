module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverseBound

/-!
# Constrained minimisation of a sum of squares by pseudo-inverses

Let the form `‖T x‖²`, `T` injective, be constrained by `Q x = z`.  With `G = (T^* T)⁻¹` its
covariance, put `S = (Q T⁺)^*` (`ContinuousLinearMap.dualConstraint`), so that `Q G Q^* = S^* S`.
Then

* the inverse of the covariance of `Q x` is `(Q G Q^*)⁻¹ = S⁺ (S⁺)^*`;
* the minimiser is `G Q^* (Q G Q^*)⁻¹ = T⁺ (S⁺)^*`;
* the constrained covariance is `C = G - G Q^* (Q G Q^*)⁻¹ Q G = T⁺ (1 - S S⁺) (T⁺)^*`.

Each is a product of pseudo-inverses and projections.  So the coercivity constants `c` of `T` and
`κ` of `S`, `κ² ≤ Q G Q^*`, bound them by `κ⁻²`, `c⁻¹ κ⁻¹` and `c⁻²`.

**The energy estimate** (`ContinuousLinearMap.norm_comp_constrainedCov_comp_adjoint_le`): if
`‖A₁ y‖ ≤ K₁ ‖T y‖` and `‖A₂ y‖ ≤ K₂ ‖T y‖` for `y ∈ ker Q`, then `‖A₁ C A₂^*‖ ≤ K₁ K₂`.  It needs
no coercivity, so it holds with one constant also where the norm of `C` is not bounded.

## Main definitions

* `ContinuousLinearMap.dualConstraint T Q`: the map `S = (Q T⁺)^*`.
* `ContinuousLinearMap.constrainedCov T S`: the operator `T⁺ (1 - S S⁺) (T⁺)^*`.

## Main statements

* `ContinuousLinearMap.averageCovariance_adjoint_comp_self`,
  `ContinuousLinearMap.blockFormInverse_adjoint_comp_self`,
  `ContinuousLinearMap.minimiser_eq_pinv_comp_adjoint_pinv`,
  `ContinuousLinearMap.constrainedMinimiser_adjoint_comp_self`,
  `ContinuousLinearMap.covariance_eq_constrainedCov`: the formulas above.
* `ContinuousLinearMap.mul_norm_le_norm_dualConstraint`: `S` is coercive if `κ² ≤ Q G Q^*`.
* `ContinuousLinearMap.norm_pinv_comp_adjoint_pinv_le`,
  `ContinuousLinearMap.norm_constrainedCov_le`: the bounds.
* `ContinuousLinearMap.norm_comp_constrainedCov_comp_adjoint_le`,
  `ContinuousLinearMap.re_inner_constrainedCov_le`: the energy estimates.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (c), "The term `H^* K' C_G K' H` at
  `U = 1`", where the constrained covariance is estimated by its energy; `S-prop:current-terms` (d)
  and `S-lem:coercive-step`, where these estimates replace kernel decay.
-/

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 E F G H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [FiniteDimensional 𝕜 G] [CompleteSpace G] {T : E →L[𝕜] F} {S : G →L[𝕜] F} {Q : E →L[𝕜] G}
  {c κ : ℝ}

/-! ### The dual constraint and the formulas -/

/-- **The dual constraint** `S = (Q T⁺)^*`: in the variable `y = T x` the constraint `Q x = z` is
`S^* y = z`, and `Q (T^* T)⁻¹ Q^* = S^* S` (`averageCovariance_adjoint_comp_self`). -/
def dualConstraint (T : E →L[𝕜] F) (Q : E →L[𝕜] G) : G →L[𝕜] F :=
  adjoint (Q ∘L T.pinv)

omit [CompleteSpace E] [FiniteDimensional 𝕜 G] in
@[simp]
theorem adjoint_dualConstraint (T : E →L[𝕜] F) (Q : E →L[𝕜] G) :
    adjoint (T.dualConstraint Q) = Q ∘L T.pinv :=
  adjoint_adjoint _

/-- **The constrained covariance in terms of pseudo-inverses**, `T⁺ (1 - S S⁺) (T⁺)^*`.  For the
dual constraint `S` of `Q` it is the covariance of the form `‖T x‖²` on `ker Q`
(`covariance_eq_constrainedCov`). -/
def constrainedCov (T : E →L[𝕜] F) (S : G →L[𝕜] F) : E →L[𝕜] E :=
  T.pinv ∘L (.id 𝕜 F - S ∘L S.pinv) ∘L adjoint T.pinv

/-- **`Q (T^* T)⁻¹ Q^* = S^* S`** for the dual constraint `S`. -/
theorem averageCovariance_adjoint_comp_self (hT : Function.Injective T) (Q : E →L[𝕜] G) :
    LinearMap.averageCovariance (adjoint T ∘L T : E →L[𝕜] E) (Q : E →ₗ[𝕜] G) =
      (adjoint (T.dualConstraint Q) ∘L T.dualConstraint Q : G →L[𝕜] G) := by
  rw [LinearMap.averageCovariance, ← coe_ringInverse, ringInverse_adjoint_comp_self hT,
    adjoint_dualConstraint, dualConstraint, adjoint_comp, adjoint_toLinearMap]
  rfl

/-- **`(Q (T^* T)⁻¹ Q^*)⁻¹ = S⁺ (S⁺)^*`** for the dual constraint `S`, if it is injective. -/
theorem blockFormInverse_adjoint_comp_self (hT : Function.Injective T)
    (hS : Function.Injective (T.dualConstraint Q)) :
    LinearMap.blockFormInverse (adjoint T ∘L T : E →L[𝕜] E) (Q : E →ₗ[𝕜] G) =
      ((T.dualConstraint Q).pinv ∘L adjoint (T.dualConstraint Q).pinv : G →L[𝕜] G) := by
  rw [LinearMap.blockFormInverse, averageCovariance_adjoint_comp_self hT, ← coe_ringInverse,
    ringInverse_adjoint_comp_self hS]

/-- **The minimiser** `(T^* T)⁻¹ Q^* (Q (T^* T)⁻¹ Q^*)⁻¹ = T⁺ (S⁺)^*` of the form `‖T x‖²` under
`Q x = z` (over `ℝ` it is `LinearMap.constrainedMinimiser`,
`constrainedMinimiser_adjoint_comp_self`). -/
theorem minimiser_eq_pinv_comp_adjoint_pinv (hT : Function.Injective T)
    (hS : Function.Injective (T.dualConstraint Q)) :
    Ring.inverse ((adjoint T ∘L T : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ LinearMap.adjoint (Q : E →ₗ[𝕜] G) ∘ₗ
        LinearMap.blockFormInverse (adjoint T ∘L T : E →L[𝕜] E) (Q : E →ₗ[𝕜] G) =
      (T.pinv ∘L adjoint (T.dualConstraint Q).pinv : G →L[𝕜] E) := by
  have h : T.pinv ∘L adjoint T.pinv ∘L adjoint Q ∘L (T.dualConstraint Q).pinv ∘L
      adjoint (T.dualConstraint Q).pinv = T.pinv ∘L adjoint (T.dualConstraint Q).pinv := by
    rw [← comp_assoc (adjoint T.pinv), ← adjoint_comp]
    exact congrArg (T.pinv ∘L ·) (comp_pinv_comp_adjoint_pinv _)
  rw [blockFormInverse_adjoint_comp_self hT hS, ← coe_ringInverse, ringInverse_adjoint_comp_self hT,
    adjoint_toLinearMap, ← h]
  rfl

/-- **The minimiser of the form `‖T x‖²` under `Q x = z`** over `ℝ`
(`LinearMap.constrainedMinimiser`)
is `T⁺ (S⁺)^*`, `S` the dual constraint. -/
theorem constrainedMinimiser_adjoint_comp_self {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [CompleteSpace G] {T : E →L[ℝ] F}
    {Q : E →L[ℝ] G} (hT : Function.Injective T) (hS : Function.Injective (T.dualConstraint Q)) :
    LinearMap.constrainedMinimiser (adjoint T ∘L T : E →L[ℝ] E) (Q : E →ₗ[ℝ] G) =
      (T.pinv ∘L adjoint (T.dualConstraint Q).pinv : G →L[ℝ] E) :=
  minimiser_eq_pinv_comp_adjoint_pinv hT hS

/-- **The covariance of the form `‖T x‖²` on `ker Q`**: with `G = (T^* T)⁻¹`,
`G - G Q^* (Q G Q^*)⁻¹ Q G = T⁺ (1 - S S⁺) (T⁺)^*`. -/
theorem covariance_eq_constrainedCov (hT : Function.Injective T)
    (hS : Function.Injective (T.dualConstraint Q)) :
    Ring.inverse ((adjoint T ∘L T : E →L[𝕜] E) : E →ₗ[𝕜] E) -
        (Ring.inverse ((adjoint T ∘L T : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ
          LinearMap.adjoint (Q : E →ₗ[𝕜] G) ∘ₗ
            LinearMap.blockFormInverse (adjoint T ∘L T : E →L[𝕜] E) (Q : E →ₗ[𝕜] G)) ∘ₗ
          Q ∘ₗ Ring.inverse ((adjoint T ∘L T : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      (T.constrainedCov (T.dualConstraint Q) : E →L[𝕜] E) := by
  rw [minimiser_eq_pinv_comp_adjoint_pinv hT hS, ← coe_ringInverse,
    ringInverse_adjoint_comp_self hT]
  have h : adjoint (T.dualConstraint Q).pinv ∘L Q ∘L T.pinv =
      T.dualConstraint Q ∘L (T.dualConstraint Q).pinv := by
    rw [← adjoint_dualConstraint, adjoint_pinv_comp_adjoint]
  have h' : T.constrainedCov (T.dualConstraint Q) = T.pinv ∘L adjoint T.pinv -
      (T.pinv ∘L adjoint (T.dualConstraint Q).pinv) ∘L Q ∘L T.pinv ∘L adjoint T.pinv := by
    rw [constrainedCov, sub_comp, id_comp, comp_sub, ← h]
    rfl
  rw [h']
  rfl

/-! ### The bounds -/

omit [CompleteSpace E] in
/-- **`Q` vanishes on the values `T⁺ (1 - S S⁺) y`** for the dual constraint `S` of `Q`. -/
theorem comp_pinv_comp_id_sub_dualConstraint (T : E →L[𝕜] F) (Q : E →L[𝕜] G) :
    Q ∘L T.pinv ∘L (.id 𝕜 F - T.dualConstraint Q ∘L (T.dualConstraint Q).pinv) = 0 := by
  rw [← comp_assoc, ← adjoint_dualConstraint, adjoint_comp_id_sub_comp_pinv]

/-- **The dual constraint is coercive** if `κ² ‖z‖² ≤ ⟪z, Q (T^* T)⁻¹ Q^* z⟫`. -/
theorem mul_norm_le_norm_dualConstraint (hT : Function.Injective T)
    (h : ∀ z, κ ^ 2 * ‖z‖ ^ 2 ≤ RCLike.re ⟪z,
      LinearMap.averageCovariance (adjoint T ∘L T : E →L[𝕜] E) (Q : E →ₗ[𝕜] G) z⟫_𝕜) (z : G) :
    κ * ‖z‖ ≤ ‖T.dualConstraint Q z‖ := by
  have hz := h z
  rw [averageCovariance_adjoint_comp_self hT, coe_coe, comp_apply, adjoint_inner_right,
    inner_self_eq_norm_sq, ← mul_pow] at hz
  exact le_of_sq_le_sq hz (norm_nonneg _)

omit [CompleteSpace E] [FiniteDimensional 𝕜 G] in
/-- `‖(Q T⁺)^*‖ ≤ ‖Q‖ c⁻¹`. -/
theorem norm_dualConstraint_le (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) (Q : E →L[𝕜] G) :
    ‖T.dualConstraint Q‖ ≤ ‖Q‖ * c⁻¹ := by
  rw [dualConstraint, LinearIsometryEquiv.norm_map]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_pinv_le hc hT) (norm_nonneg _))

omit [CompleteSpace E] in
/-- **The bound of the minimiser**: `‖T⁺ (S⁺)^*‖ ≤ c⁻¹ κ⁻¹`. -/
theorem norm_pinv_comp_adjoint_pinv_le (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) (hκ : 0 < κ)
    (hS : ∀ z, κ * ‖z‖ ≤ ‖S z‖) : ‖T.pinv ∘L adjoint S.pinv‖ ≤ c⁻¹ * κ⁻¹ := by
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul (norm_pinv_le hc hT) (norm_pinv_le hκ hS) (norm_nonneg _) (inv_nonneg.2 hc.le)

omit [CompleteSpace G] in
/-- **The bound of the constrained covariance**: `‖T⁺ (1 - S S⁺) (T⁺)^*‖ ≤ c⁻²`, for every `S`. -/
theorem norm_constrainedCov_le (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) (S : G →L[𝕜] F) :
    ‖T.constrainedCov S‖ ≤ c⁻¹ ^ 2 := by
  refine (opNorm_comp_le _ _).trans ?_
  rw [sq]
  refine mul_le_mul (norm_pinv_le hc hT) ((opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_id_sub_comp_pinv_le S)).trans ?_))
    (norm_nonneg _) (inv_nonneg.2 hc.le)
  exact norm_adjoint_pinv_le hc hT

/-! ### The energy estimates -/

variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **A map bounded by the energy on `ker Q`**: if `‖A y‖ ≤ K ‖T y‖` for `y ∈ ker Q`, then
`‖A T⁺ (1 - S S⁺)‖ ≤ K` for the dual constraint `S` of `Q`. -/
theorem norm_comp_pinv_comp_id_sub_dualConstraint_le {A : E →L[𝕜] H₁} {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ y, Q y = 0 → ‖A y‖ ≤ K * ‖T y‖) :
    ‖A ∘L T.pinv ∘L (.id 𝕜 F - T.dualConstraint Q ∘L (T.dualConstraint Q).pinv)‖ ≤ K := by
  refine opNorm_le_bound _ hK fun w ↦ ?_
  set P := ContinuousLinearMap.id 𝕜 F - T.dualConstraint Q ∘L (T.dualConstraint Q).pinv with hP
  refine (hA (T.pinv (P w)) (congr($(comp_pinv_comp_id_sub_dualConstraint T Q) w))).trans
    (mul_le_mul_of_nonneg_left ?_ hK)
  exact (LinearMap.norm_apply_pinv_apply_le (T : E →ₗ[𝕜] F) (P w)).trans
    ((P.le_of_opNorm_le (norm_id_sub_comp_pinv_le _) w).trans_eq (one_mul _))

/-- **The energy estimate of the constrained covariance**: if `‖A₁ y‖ ≤ K₁ ‖T y‖` and
`‖A₂ y‖ ≤ K₂ ‖T y‖` for `y ∈ ker Q`, then `‖A₁ C A₂^*‖ ≤ K₁ K₂`.  No coercivity is assumed. -/
theorem norm_comp_constrainedCov_comp_adjoint_le {A₁ : E →L[𝕜] H₁} {A₂ : E →L[𝕜] H₂} {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hA₁ : ∀ y, Q y = 0 → ‖A₁ y‖ ≤ K₁ * ‖T y‖)
    (hA₂ : ∀ y, Q y = 0 → ‖A₂ y‖ ≤ K₂ * ‖T y‖) :
    ‖A₁ ∘L T.constrainedCov (T.dualConstraint Q) ∘L adjoint A₂‖ ≤ K₁ * K₂ := by
  set P := ContinuousLinearMap.id 𝕜 F - T.dualConstraint Q ∘L (T.dualConstraint Q).pinv with hP
  have hPP : P ∘L P = P := id_sub_comp_pinv_comp_self _
  have h : A₁ ∘L T.constrainedCov (T.dualConstraint Q) ∘L adjoint A₂ =
      (A₁ ∘L T.pinv ∘L P) ∘L adjoint (A₂ ∘L T.pinv ∘L P) := by
    rw [adjoint_comp, adjoint_comp, hP, adjoint_id_sub_comp_pinv, ← hP, constrainedCov, ← hP]
    conv_lhs => rw [← hPP]
    simp only [comp_assoc]
  rw [h]
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul (norm_comp_pinv_comp_id_sub_dualConstraint_le hK₁ hA₁)
    (norm_comp_pinv_comp_id_sub_dualConstraint_le hK₂ hA₂) (norm_nonneg _) hK₁

/-- **The energy estimate for one source**: if `|⟪x, y⟫| ≤ K ‖T y‖` for `y ∈ ker Q`, then
`⟪x, C x⟫ ≤ K²`. -/
theorem re_inner_constrainedCov_le {x : E} {K : ℝ} (hK : 0 ≤ K)
    (hx : ∀ y, Q y = 0 → ‖⟪x, y⟫_𝕜‖ ≤ K * ‖T y‖) :
    RCLike.re ⟪x, T.constrainedCov (T.dualConstraint Q) x⟫_𝕜 ≤ K ^ 2 := by
  have h := norm_comp_constrainedCov_comp_adjoint_le (A₁ := innerSL 𝕜 x) (A₂ := innerSL 𝕜 x) hK hK
    hx hx
  have h1 : adjoint (innerSL 𝕜 x) (1 : 𝕜) = x := ext_inner_left 𝕜 fun y ↦ by
    rw [adjoint_inner_right]
    simp
  have := (le_opNorm _ (1 : 𝕜)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [comp_apply, comp_apply, h1, norm_one, mul_one, ← sq] at this
  exact (RCLike.re_le_norm _).trans this

end ContinuousLinearMap
