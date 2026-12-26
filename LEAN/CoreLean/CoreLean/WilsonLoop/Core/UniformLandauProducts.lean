module

public import CoreLean.WilsonLoop.Core.UniformLandauGauge

/-!
# The products of the propagators of the Landau gauge with the first differences

For data `C`, `D`, `Q`, `P` of the Landau operators with the bounds of `IsUniformLandau`, the maps
`C` and `D`, whose norms are not bounded uniformly in the level, are bounded with their derivatives
after a propagator: `D G'`, `D G' D^*`, `C Δ_𝖺⁻¹` and `R D^* Δ_𝖺⁻¹`.  Each is a component of
`T (T^* T)⁻¹ = (T⁺)^*` or of `T T⁺`, for the pair `T = (D, P)` with `T^* T = Δ'_𝖺` and for
`T = landauMap` with `T^* T = Δ_𝖺`.

## Main statements

* `IsUniformLandau.norm_gradient_comp_propagator_le`,
  `IsUniformLandau.norm_gradient_comp_propagator_comp_adjoint_le`,
  `IsUniformLandau.norm_curvature_comp_propagator_le`,
  `IsUniformLandau.norm_divergence_comp_propagator_le`: the norms.
* `IsUniformLandau.gradient_comp_propagator` and its companions: the derivatives.

## References

* Core `def:landau-operators`, `thm:propagators`(i); Supplement `S-prop:current-terms`(d),
  `S-lem:coercive-step`.
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

/-- The norm of the projection of the triple `(W, (Y, Z))` to the middle component. -/
private theorem norm_adjoint_inlL2_comp_adjoint_inrL2_le {𝕜 W Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z] :
    ‖adjoint (inlL2 𝕜 Y Z) ∘L adjoint (inrL2 𝕜 W (WithLp 2 (Y × Z)))‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans ((mul_le_mul norm_adjoint_inlL2_le norm_adjoint_inrL2_le
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

namespace CoreLean.WilsonLoop.IsUniformLandau

variable {𝕜 X W Y Yb Z V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W] [CompleteSpace W]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Yb] [InnerProductSpace 𝕜 Yb] [FiniteDimensional 𝕜 Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z] [CompleteSpace Z]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]
  [NormedSpace ℝ Yb] [IsScalarTower ℝ 𝕜 Yb] [NormedSpace ℝ Z] [IsScalarTower ℝ 𝕜 Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C : V → X →L[𝕜] W} {D : V → Y →L[𝕜] X} {Q : V → X →L[𝕜] Z} {P : V → Y →L[𝕜] Yb} {x : V}
  {c K : ℝ}

section Algebra

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [NormedSpace ℝ Yb] [IsScalarTower ℝ 𝕜 Yb]

/-- `D G' = ι₁^* (T⁺)^*` for `T = (D, P)`. -/
theorem _root_.CoreLean.WilsonLoop.comp_ringInverse_constraintLaplacianL {D : Y →L[𝕜] X}
    {P : Y →L[𝕜] Yb} (hi : Function.Injective (D.prodL2 P)) :
    D ∘L Ring.inverse (constraintLaplacianL D P 1) =
      adjoint (inlL2 𝕜 X Yb) ∘L adjoint (D.prodL2 P).pinv := by
  rw [← comp_ringInverse_adjoint_comp_self hi, ← constraintLaplacianL_one, ← comp_assoc,
    adjoint_inlL2_comp_prodL2]

/-- `D G' D^* = ι₁^* (T T⁺) ι₁` for `T = (D, P)`. -/
theorem _root_.CoreLean.WilsonLoop.comp_ringInverse_constraintLaplacianL_comp_adjoint
    {D : Y →L[𝕜] X} {P : Y →L[𝕜] Yb} (hi : Function.Injective (D.prodL2 P)) :
    D ∘L Ring.inverse (constraintLaplacianL D P 1) ∘L adjoint D =
      adjoint (inlL2 𝕜 X Yb) ∘L (D.prodL2 P ∘L (D.prodL2 P).pinv) ∘L inlL2 𝕜 X Yb := by
  rw [← comp_assoc, comp_ringInverse_constraintLaplacianL hi, ← adjoint_prodL2_comp_inlL2 D P,
    comp_assoc, ← comp_assoc _ (adjoint (D.prodL2 P)), adjoint_pinv_comp_adjoint]

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [NormedSpace ℝ Z] [IsScalarTower ℝ 𝕜 Z] in
/-- `averageCovarianceL` is `LinearMap.averageCovariance`. -/
theorem _root_.CoreLean.WilsonLoop.coe_averageCovarianceL (T : X →L[𝕜] X) (Q : X →L[𝕜] Z) :
    (averageCovarianceL T Q : Z →ₗ[𝕜] Z) =
      LinearMap.averageCovariance (T : X →ₗ[𝕜] X) (Q : X →ₗ[𝕜] Z) := by
  rw [LinearMap.averageCovariance, adjoint_toLinearMap, ← coe_ringInverse]
  rfl

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]
  [NormedSpace ℝ Z] [IsScalarTower ℝ 𝕜 Z] in
/-- The component `R D^*` of `landauMap`. -/
theorem _root_.CoreLean.WilsonLoop.adjoint_inlL2_comp_adjoint_inrL2_comp_landauMap
    (C : X →L[𝕜] W) (D : Y →L[𝕜] X) (Q : X →L[𝕜] Z) (P : Y →L[𝕜] Yb) :
    (adjoint (inlL2 𝕜 Y Z) ∘L adjoint (inrL2 𝕜 W (WithLp 2 (Y × Z)))) ∘L landauMap C D Q P =
      landauDivergence D P := by
  rw [landauMap, comp_assoc, adjoint_inrL2_comp_prodL2, adjoint_inlL2_comp_prodL2]

end Algebra

variable (h : IsUniformLandau c K C D Q P x)
include h

/-! ### The norms -/

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
/-- **`D G'` is bounded.** -/
theorem norm_gradient_comp_propagator_le :
    ‖D x ∘L Ring.inverse (constraintLaplacianL (D x) (P x) 1)‖ ≤ c⁻¹ := by
  rw [comp_ringInverse_constraintLaplacianL h.injective_prodL2]
  exact (opNorm_comp_le _ _).trans ((mul_le_mul norm_adjoint_inlL2_le
    (norm_adjoint_pinv_le h.pos h.mul_norm_le_prodL2) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
/-- **`D G' D^*` is bounded.** -/
theorem norm_gradient_comp_propagator_comp_adjoint_le :
    ‖D x ∘L Ring.inverse (constraintLaplacianL (D x) (P x) 1) ∘L adjoint (D x)‖ ≤ 1 := by
  rw [comp_ringInverse_constraintLaplacianL_comp_adjoint h.injective_prodL2]
  have h₁ := (opNorm_comp_le ((D x).prodL2 (P x) ∘L ((D x).prodL2 (P x)).pinv) _).trans
    (mul_le_mul (norm_comp_pinv_le _) norm_inlL2_le (norm_nonneg _) zero_le_one)
  exact (opNorm_comp_le _ _).trans ((mul_le_mul norm_adjoint_inlL2_le h₁ (norm_nonneg _)
    zero_le_one).trans_eq (by ring))

/-- `J T Δ_𝖺⁻¹ = J (T⁺)^*` for `T = landauMap`. -/
theorem comp_landauMap_comp_propagator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (J : WithLp 2 (W × WithLp 2 (Y × Z)) →L[𝕜] E) :
    (J ∘L landauMap (C x) (D x) (Q x) (P x)) ∘L Ring.inverse
        (landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1) =
      J ∘L adjoint (landauMap (C x) (D x) (Q x) (P x)).pinv := by
  rw [h.landauOperatorL_eq, comp_assoc, comp_ringInverse_adjoint_comp_self
    (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_landauMap)]

/-- `J T Δ_𝖺⁻¹` is bounded for `T = landauMap` and `‖J‖ ≤ 1`. -/
theorem norm_comp_landauMap_comp_propagator_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {J : WithLp 2 (W × WithLp 2 (Y × Z)) →L[𝕜] E} (hJ : ‖J‖ ≤ 1) :
    ‖(J ∘L landauMap (C x) (D x) (Q x) (P x)) ∘L Ring.inverse
      (landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1)‖ ≤ c⁻¹ := by
  rw [h.comp_landauMap_comp_propagator]
  exact (opNorm_comp_le _ _).trans ((mul_le_mul hJ
    (norm_adjoint_pinv_le h.pos h.mul_norm_le_landauMap) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))

/-- **`C Δ_𝖺⁻¹` is bounded.** -/
theorem norm_curvature_comp_propagator_le :
    ‖C x ∘L Ring.inverse (landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1)‖ ≤
      c⁻¹ := by
  simpa only [landauMap, adjoint_inlL2_comp_prodL2] using
    h.norm_comp_landauMap_comp_propagator_le norm_adjoint_inlL2_le

/-- **`R D^* Δ_𝖺⁻¹` is bounded.** -/
theorem norm_divergence_comp_propagator_le :
    ‖(landauProjectionL (D x) (P x) 1 ∘L adjoint (D x)) ∘L Ring.inverse
      (landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1)‖ ≤ c⁻¹ := by
  have h₁ := h.norm_comp_landauMap_comp_propagator_le
    (norm_adjoint_inlL2_comp_adjoint_inrL2_le (𝕜 := 𝕜) (W := W) (Y := Y) (Z := Z))
  rwa [adjoint_inlL2_comp_adjoint_inrL2_comp_landauMap,
    ← landauProjectionL_comp_adjoint h.injective_prodL2 h.injective_gaugeConstraint] at h₁

/-! ### The derivatives -/

variable [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
/-- **The derivative of `D G'`.** -/
theorem gradient_comp_propagator :
    HasFDerivBound (fun t ↦ D t ∘L Ring.inverse (constraintLaplacianL (D t) (P t) 1))
      (2 * c⁻¹ ^ 2 * (K + K)) x := by
  refine ((h.gradient.prodL2 h.gaugeAverage).comp_adjoint_pinv h.pos h.mul_norm_le_prodL2
    norm_adjoint_inlL2_le).congr ?_
  filter_upwards [h.eventually_injective_prodL2_and_gaugeConstraint] with t ht
  exact comp_ringInverse_constraintLaplacianL ht.1

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
/-- **The derivative of `D G' D^*`.** -/
theorem gradient_comp_propagator_comp_adjoint :
    HasFDerivBound (fun t ↦ D t ∘L Ring.inverse (constraintLaplacianL (D t) (P t) 1) ∘L
      adjoint (D t)) (2 * c⁻¹ * (K + K)) x := by
  have hE := (h.gradient.prodL2 h.gaugeAverage).comp_pinv h.pos h.mul_norm_le_prodL2
  have h₁ := hE.clm_comp (HasFDerivBound.const (inlL2 𝕜 X Yb) x) (norm_comp_pinv_le _)
    norm_inlL2_le
  have n₁ := (opNorm_comp_le ((D x).prodL2 (P x) ∘L ((D x).prodL2 (P x)).pinv) _).trans
    (mul_le_mul (norm_comp_pinv_le _) (norm_inlL2_le (𝕜 := 𝕜) (F₁ := X) (F₂ := Yb))
      (norm_nonneg _) zero_le_one)
  refine (((HasFDerivBound.const (adjoint (inlL2 𝕜 X Yb)) x).clm_comp h₁
    norm_adjoint_inlL2_le n₁).congr ?_).mono (le_of_eq (by ring))
  filter_upwards [h.eventually_injective_prodL2_and_gaugeConstraint] with t ht
  exact comp_ringInverse_constraintLaplacianL_comp_adjoint ht.1

/-- The derivative of `J T Δ_𝖺⁻¹` for `T = landauMap` and `‖J‖ ≤ 1`. -/
theorem comp_landauMap_comp_propagator_hasFDerivBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {J : WithLp 2 (W × WithLp 2 (Y × Z)) →L[𝕜] E} (hJ : ‖J‖ ≤ 1) :
    HasFDerivBound (fun t ↦ (J ∘L landauMap (C t) (D t) (Q t) (P t)) ∘L Ring.inverse
      (landauOperatorL (adjoint (C t) ∘L C t) (D t) (Q t) (P t) 1 1))
        (2 * c⁻¹ ^ 2 * uniformLandauConst c K) x := by
  refine (h.hasFDerivBound_landauMap.comp_adjoint_pinv h.pos h.mul_norm_le_landauMap hJ).congr ?_
  filter_upwards [h.eventually_landauOperatorL_eq, h.eventually_injective_landauMap] with t h₁ h₂
  rw [h₁, comp_assoc, comp_ringInverse_adjoint_comp_self h₂]

/-- **The derivative of `C Δ_𝖺⁻¹`.** -/
theorem curvature_comp_propagator :
    HasFDerivBound (fun t ↦ C t ∘L Ring.inverse
      (landauOperatorL (adjoint (C t) ∘L C t) (D t) (Q t) (P t) 1 1))
        (2 * c⁻¹ ^ 2 * uniformLandauConst c K) x := by
  simpa only [landauMap, adjoint_inlL2_comp_prodL2] using
    h.comp_landauMap_comp_propagator_hasFDerivBound norm_adjoint_inlL2_le

/-- **The derivative of `R D^* Δ_𝖺⁻¹`.** -/
theorem divergence_comp_propagator :
    HasFDerivBound (fun t ↦ (landauProjectionL (D t) (P t) 1 ∘L adjoint (D t)) ∘L Ring.inverse
      (landauOperatorL (adjoint (C t) ∘L C t) (D t) (Q t) (P t) 1 1))
        (2 * c⁻¹ ^ 2 * uniformLandauConst c K) x := by
  have h₁ := h.comp_landauMap_comp_propagator_hasFDerivBound
    (norm_adjoint_inlL2_comp_adjoint_inrL2_le (𝕜 := 𝕜) (W := W) (Y := Y) (Z := Z))
  simp only [adjoint_inlL2_comp_adjoint_inrL2_comp_landauMap] at h₁
  refine h₁.congr ?_
  filter_upwards [h.eventually_injective_prodL2_and_gaugeConstraint] with t ht
  rw [landauProjectionL_comp_adjoint ht.1 ht.2]

end CoreLean.WilsonLoop.IsUniformLandau
