module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverseBound
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The derivative of the pseudo-inverse

Let `T : E → F` be an injective linear map of finite-dimensional inner product spaces over `ℝ` or
`ℂ`.  The pseudo-inverse `S ↦ S⁺` is real differentiable at `T`, with the derivative
`A ↦ -T⁺ A T⁺ + T⁺ (T⁺)^* A^* (1 - T T⁺)` (`ContinuousLinearMap.hasFDerivAt_pinv`), of norm at most
`2 ‖T⁺‖²`.  The orthogonal projection `S S⁺` onto the range has the derivative
`A ↦ (1 - T T⁺) A T⁺ + ((1 - T T⁺) A T⁺)^*` (`ContinuousLinearMap.hasFDerivAt_comp_pinv`), of norm
at most `2 ‖T⁺‖`.

If `c ‖x‖ ≤ ‖T x‖`, the bounds are `2 c⁻² ‖A‖` and `2 c⁻¹ ‖A‖`.  So for a family `B(t)` the bounds
of the derivatives of `B⁺`, of `B B⁺` and of `(B^* B)⁻¹ = B⁺ (B⁺)^*` involve the coercivity constant
at the point and the norm of `B'` only, not the dimensions.  Coercivity near the point is not
assumed.

The proof is the identity `S⁺ - T⁺ = -S⁺ (S - T) T⁺ + S⁺ (S⁺)^* (S - T)^* (1 - T T⁺)` for injective
`S` and `T` (`ContinuousLinearMap.pinv_sub_pinv`), and the continuity of `S ↦ S⁺` at `T`.

## Main definitions

* `ContinuousLinearMap.pinvDeriv T`: the derivative of `S ↦ S⁺` at `T`.
* `ContinuousLinearMap.compPinvDeriv T`: the derivative of `S ↦ S S⁺` at `T`.

## Main statements

* `ContinuousLinearMap.continuousAt_pinv`.
* `ContinuousLinearMap.hasFDerivAt_pinv`, `ContinuousLinearMap.hasFDerivAt_comp_pinv`, and
  `HasFDerivAt.pinv`, `HasFDerivAt.comp_pinv` for families.
* `ContinuousLinearMap.norm_pinvDeriv_apply_le`, `ContinuousLinearMap.norm_compPinvDeriv_apply_le`,
  and `norm_fderiv_pinv_le`, `norm_fderiv_comp_pinv_le` for families.

## Implementation notes

The adjoint is conjugate linear, so the derivatives are real also over `ℂ`.  The derivative of the
projections onto the kernels of a family of maps onto, over `ℝ`, is in
`Analysis/Calculus/FDeriv/StarProjection.lean`.

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Calculus.lean`, with the other
derivatives of the constructions of inner product spaces.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:current-terms` (d), `S-lem:coercive-step`,
  `S-prop:top-level` (c) (the derivative of `(DᵀD)⁻¹ Dᵀ`).
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [CompleteSpace F] {S T : E →L[𝕜] F}

/-- **The pseudo-inverse is continuous at an injective map**, near which it is `(S^* S)⁻¹ S^*`. -/
theorem continuousAt_pinv (hT : Function.Injective T) :
    ContinuousAt (pinv : (E →L[𝕜] F) → F →L[𝕜] E) T := by
  have hA : Continuous fun S : E →L[𝕜] F ↦ adjoint S := adjoint.continuous
  have hi : ContinuousAt (fun S : E →L[𝕜] F ↦ Ring.inverse (adjoint S ∘L S)) T :=
    ContinuousAt.comp (g := Ring.inverse) (f := fun S : E →L[𝕜] F ↦ adjoint S ∘L S)
      (NormedRing.inverse_continuousAt (isUnit_adjoint_comp_self hT).unit)
      (hA.clm_comp continuous_id).continuousAt
  refine (hi.clm_comp hA.continuousAt).congr ?_
  filter_upwards [isOpen_injective.mem_nhds hT] with S hS
  exact (pinv_eq_ringInverse_comp_adjoint hS).symm

/-! ### The derivatives -/

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- **The derivative of the pseudo-inverse** at `T`:
`A ↦ -T⁺ A T⁺ + T⁺ (T⁺)^* A^* (1 - T T⁺)`, a real linear map (`hasFDerivAt_pinv`). -/
def pinvDeriv (T : E →L[𝕜] F) : (E →L[𝕜] F) →L[ℝ] (F →L[𝕜] E) :=
  LinearMap.mkContinuous
    { toFun A := -(T.pinv ∘L A ∘L T.pinv) +
        T.pinv ∘L adjoint T.pinv ∘L adjoint A ∘L (.id 𝕜 F - T ∘L T.pinv)
      map_add' A B := by
        simp only [map_add, add_comp, comp_add]
        abel
      map_smul' r A := by
        simp only [← realAdjoint_apply, map_smul, smul_comp, comp_smul, smul_add, smul_neg,
          RingHom.id_apply] }
    (2 * ‖T.pinv‖ ^ 2) fun A ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, two_mul, add_mul]
      refine add_le_add ?_ ?_
      · refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
          (norm_nonneg _)).trans_eq ?_)
        ring
      · refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_adjoint_comp_id_sub_comp_pinv_le T A)
            (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_)
        rw [LinearIsometryEquiv.norm_map]
        ring

@[simp]
theorem pinvDeriv_apply (T A : E →L[𝕜] F) :
    pinvDeriv T A = -(T.pinv ∘L A ∘L T.pinv) +
      T.pinv ∘L adjoint T.pinv ∘L adjoint A ∘L (.id 𝕜 F - T ∘L T.pinv) :=
  rfl

/-- `‖DT⁺[A]‖ ≤ 2 ‖T⁺‖² ‖A‖`. -/
theorem norm_pinvDeriv_apply_le (T A : E →L[𝕜] F) :
    ‖pinvDeriv T A‖ ≤ 2 * ‖T.pinv‖ ^ 2 * ‖A‖ :=
  (pinvDeriv T).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by positivity) _) A

/-- **The bound of the derivative of the pseudo-inverse at a coercive map**: `2 c⁻² ‖A‖`. -/
theorem norm_pinvDeriv_apply_le_of_forall_mul_norm_le {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) (A : E →L[𝕜] F) : ‖pinvDeriv T A‖ ≤ 2 * c⁻¹ ^ 2 * ‖A‖ := by
  refine (norm_pinvDeriv_apply_le T A).trans ?_
  gcongr
  exact norm_pinv_le hc hT

/-- **The pseudo-inverse is real differentiable at an injective map** `T`, with the derivative
`A ↦ -T⁺ A T⁺ + T⁺ (T⁺)^* A^* (1 - T T⁺)`. -/
theorem hasFDerivAt_pinv (hT : Function.Injective T) :
    HasFDerivAt (pinv : (E →L[𝕜] F) → F →L[𝕜] E) (pinvDeriv T) T := by
  -- the coefficient of `‖S - T‖` in the bound of the remainder, which tends to zero
  let g (S : E →L[𝕜] F) : ℝ := ‖S.pinv - T.pinv‖ * ‖T.pinv‖ +
    ‖S.pinv ∘L adjoint S.pinv - T.pinv ∘L adjoint T.pinv‖
  have hc := continuousAt_pinv hT
  have hA : ContinuousAt (fun S : E →L[𝕜] F ↦ adjoint S.pinv) T :=
    (adjoint : (F →L[𝕜] E) ≃ₗᵢ⋆[𝕜] (E →L[𝕜] F)).continuous.continuousAt.comp hc
  have hg : Tendsto g (𝓝 T) (𝓝 0) := by
    have h : ContinuousAt g T := ((hc.sub continuousAt_const).norm.mul continuousAt_const).add
      ((hc.clm_comp hA).sub continuousAt_const).norm
    simpa [ContinuousAt, g] using h
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
  filter_upwards [isOpen_injective.mem_nhds hT, hg.eventually_le_const hε] with S hS hgS
  have h : S.pinv - T.pinv - pinvDeriv T (S - T) = -((S.pinv - T.pinv) ∘L (S - T) ∘L T.pinv) +
      (S.pinv ∘L adjoint S.pinv - T.pinv ∘L adjoint T.pinv) ∘L adjoint (S - T) ∘L
        (.id 𝕜 F - T ∘L T.pinv) := by
    conv_lhs => rw [pinvDeriv_apply, pinv_sub_pinv (T := T) hS]
    simp only [sub_comp S.pinv, sub_comp (S.pinv ∘L _), comp_assoc]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ((?_ : _ ≤ g S * ‖S - T‖).trans
    (mul_le_mul_of_nonneg_right hgS (norm_nonneg _)))
  rw [norm_neg, add_mul]
  refine add_le_add ?_ ?_
  · refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
      (norm_nonneg _)).trans_eq ?_)
    ring
  · exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_adjoint_comp_id_sub_comp_pinv_le T _) (norm_nonneg _))

/-- **The derivative of the projection `S S⁺` onto the range** at `T`:
`A ↦ (1 - T T⁺) A T⁺ + ((1 - T T⁺) A T⁺)^*` (`hasFDerivAt_comp_pinv`). -/
def compPinvDeriv (T : E →L[𝕜] F) : (E →L[𝕜] F) →L[ℝ] (F →L[𝕜] F) :=
  LinearMap.mkContinuous
    { toFun A := (.id 𝕜 F - T ∘L T.pinv) ∘L A ∘L T.pinv +
        adjoint ((.id 𝕜 F - T ∘L T.pinv) ∘L A ∘L T.pinv)
      map_add' A B := by
        simp only [map_add, add_comp, comp_add]
        abel
      map_smul' r A := by
        simp only [← realAdjoint_apply, map_smul, smul_comp, comp_smul, smul_add,
          RingHom.id_apply] }
    (2 * ‖T.pinv‖) fun A ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, ← two_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_id_sub_comp_pinv_le T)).trans ((opNorm_comp_le _ _).trans_eq (mul_comm _ _)))

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
@[simp]
theorem compPinvDeriv_apply (T A : E →L[𝕜] F) :
    compPinvDeriv T A = (.id 𝕜 F - T ∘L T.pinv) ∘L A ∘L T.pinv +
      adjoint ((.id 𝕜 F - T ∘L T.pinv) ∘L A ∘L T.pinv) :=
  rfl

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- `‖D(T T⁺)[A]‖ ≤ 2 ‖T⁺‖ ‖A‖`. -/
theorem norm_compPinvDeriv_apply_le (T A : E →L[𝕜] F) :
    ‖compPinvDeriv T A‖ ≤ 2 * ‖T.pinv‖ * ‖A‖ :=
  (compPinvDeriv T).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by positivity) _) A

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- **The bound of the derivative of the projection onto the range of a coercive map**:
`2 c⁻¹ ‖A‖`. -/
theorem norm_compPinvDeriv_apply_le_of_forall_mul_norm_le {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) (A : E →L[𝕜] F) : ‖compPinvDeriv T A‖ ≤ 2 * c⁻¹ * ‖A‖ := by
  refine (norm_compPinvDeriv_apply_le T A).trans ?_
  gcongr
  exact norm_pinv_le hc hT

/-- **The orthogonal projection `S S⁺` onto the range is real differentiable at an injective map**
`T`, with the derivative `A ↦ (1 - T T⁺) A T⁺ + ((1 - T T⁺) A T⁺)^*`. -/
theorem hasFDerivAt_comp_pinv (hT : Function.Injective T) :
    HasFDerivAt (fun S : E →L[𝕜] F ↦ S ∘L S.pinv) (compPinvDeriv T) T := by
  have h := ((compL 𝕜 F E F).bilinearRestrictScalars ℝ).hasFDerivAt_of_bilinear
    (hasFDerivAt_id T) (hasFDerivAt_pinv hT)
  refine h.congr_fderiv (ext fun A ↦ ?_)
  change T ∘L pinvDeriv T A + A ∘L T.pinv = _
  have h₁ : T ∘L T.pinv ∘L adjoint T.pinv ∘L adjoint A ∘L (.id 𝕜 F - T ∘L T.pinv) =
      adjoint T.pinv ∘L adjoint A ∘L (.id 𝕜 F - T ∘L T.pinv) := by
    conv_rhs => rw [← comp_pinv_comp_adjoint_pinv]
    simp only [comp_assoc]
  rw [pinvDeriv_apply, compPinvDeriv_apply, comp_add, h₁, adjoint_comp, adjoint_comp,
    adjoint_id_sub_comp_pinv, sub_comp, id_comp, comp_neg, comp_assoc, comp_assoc]
  abel

end ContinuousLinearMap

/-! ### Families -/

section Family

variable {𝕜 E F V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [CompleteSpace F] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {B : V → E →L[𝕜] F} {B' : V →L[ℝ] E →L[𝕜] F} {t : V}

/-- **The derivative of the pseudo-inverse of a family**, injective at the point:
`(B⁺)' = -B⁺ B' B⁺ + B⁺ (B⁺)^* (B')^* (1 - B B⁺)`. -/
theorem HasFDerivAt.pinv (hB : HasFDerivAt B B' t) (ht : Function.Injective (B t)) :
    HasFDerivAt (fun s ↦ (B s).pinv) (ContinuousLinearMap.pinvDeriv (B t) ∘L B') t :=
  (ContinuousLinearMap.hasFDerivAt_pinv ht).comp t hB

/-- **The derivative of the projection onto the range of a family**, injective at the point:
`(B B⁺)' = (1 - B B⁺) B' B⁺ + ((1 - B B⁺) B' B⁺)^*`. -/
theorem HasFDerivAt.comp_pinv (hB : HasFDerivAt B B' t) (ht : Function.Injective (B t)) :
    HasFDerivAt (fun s ↦ B s ∘L (B s).pinv) (ContinuousLinearMap.compPinvDeriv (B t) ∘L B') t :=
  (ContinuousLinearMap.hasFDerivAt_comp_pinv ht).comp t hB

/-- The pseudo-inverse of a family is differentiable where the family is, and is injective. -/
theorem DifferentiableAt.pinv (hB : DifferentiableAt ℝ B t) (ht : Function.Injective (B t)) :
    DifferentiableAt ℝ (fun s ↦ (B s).pinv) t :=
  (hB.hasFDerivAt.pinv ht).differentiableAt

/-- **The bound of the derivative of the pseudo-inverse** of a family, coercive at the point:
`‖(B⁺)'‖ ≤ 2 c⁻² ‖B'‖`. -/
theorem norm_fderiv_pinv_le {c : ℝ} (hc : 0 < c) (hB : DifferentiableAt ℝ B t)
    (ht : ∀ x, c * ‖x‖ ≤ ‖B t x‖) (v : V) :
    ‖fderiv ℝ (fun s ↦ (B s).pinv) t v‖ ≤ 2 * c⁻¹ ^ 2 * ‖fderiv ℝ B t v‖ := by
  rw [(hB.hasFDerivAt.pinv (ContinuousLinearMap.injective_of_forall_mul_norm_le hc ht)).fderiv]
  exact ContinuousLinearMap.norm_pinvDeriv_apply_le_of_forall_mul_norm_le hc ht _

/-- **The bound of the derivative of the projection onto the range** of a family, coercive at the
point: `‖(B B⁺)'‖ ≤ 2 c⁻¹ ‖B'‖`. -/
theorem norm_fderiv_comp_pinv_le {c : ℝ} (hc : 0 < c) (hB : DifferentiableAt ℝ B t)
    (ht : ∀ x, c * ‖x‖ ≤ ‖B t x‖) (v : V) :
    ‖fderiv ℝ (fun s ↦ B s ∘L (B s).pinv) t v‖ ≤ 2 * c⁻¹ * ‖fderiv ℝ B t v‖ := by
  rw [(hB.hasFDerivAt.comp_pinv (ContinuousLinearMap.injective_of_forall_mul_norm_le hc ht)).fderiv]
  exact ContinuousLinearMap.norm_compPinvDeriv_apply_le_of_forall_mul_norm_le hc ht _

end Family
