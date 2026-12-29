module

public import CoreLean.WilsonLoop.Core.LandauSumOfSquares

/-!
# Families of Landau operators with uniform bounds

`IsUniformLandau c K C D Q P x` collects the bounds at a point `x` of a family of data of the
Landau operators (Core `def:operators`) in the units in which the spacing of the level is `1`: the
derivatives of `C` (`h = C^*C`), `D`, `Q` and `P` are at most `K`, the averages `Q`, `P` have norms
at most `1`, and the four operators which are inverted are bounded below by `c²`. The norms of `C`
and `D` are not bounded: at a level `j` they are of the order `L^j`.

From these bounds follow those of the operators of the level and of their derivatives, with
constants which depend on `c` and `K` only.

## Main definitions

* `IsUniformLandau`, `uniformLandauConst`.

## Main statements

* `IsUniformLandau.hasFDerivBound_ringInverse_constraintLaplacianL`,
  `.hasFDerivBound_ringInverse_landauOperatorL`,
  `.hasFDerivBound_ringInverse_averageCovarianceL`, `.hasFDerivBound_minimiserL`: the derivatives
  of `Δ'_𝖺⁻¹`, `Δ_𝖺⁻¹`, `(Q Δ_𝖺⁻¹ Q^*)⁻¹` and `Δ_𝖺⁻¹ Q^* (Q Δ_𝖺⁻¹ Q^*)⁻¹`.
* `IsUniformLandau.norm_ringInverse_landauOperatorL_le` and its companions: the norms.

## References

* Core `def:operators`; Supplement `S-prop:current-terms` (d), `S-lem:coercive-step`.
-/

@[expose] public section

open ContinuousLinearMap Filter
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {𝕜 X Y W Yb Z V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W] [CompleteSpace W]
  [NormedAddCommGroup Yb] [InnerProductSpace 𝕜 Yb] [FiniteDimensional 𝕜 Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z] [CompleteSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [NormedSpace ℝ W]
  [IsScalarTower ℝ 𝕜 W] [NormedSpace ℝ Yb] [IsScalarTower ℝ 𝕜 Yb] [NormedSpace ℝ Z]
  [IsScalarTower ℝ 𝕜 Z] {C : V → X →L[𝕜] W} {D : V → Y →L[𝕜] X} {P : V → Y →L[𝕜] Yb}
  {Q : V → X →L[𝕜] Z} {x : V} {c K : ℝ}

/-- **The bounds of a family of data of the Landau operators at a point** (Core
`def:operators`(ii)–(iv)), in the units in which the spacing of the level is `1`. -/
structure IsUniformLandau (c K : ℝ) (C : V → X →L[𝕜] W) (D : V → Y →L[𝕜] X)
    (Q : V → X →L[𝕜] Z) (P : V → Y →L[𝕜] Yb) (x : V) : Prop where
  pos : 0 < c
  curvature : HasFDerivBound C K x
  gradient : HasFDerivBound D K x
  average : HasFDerivBound Q K x
  gaugeAverage : HasFDerivBound P K x
  norm_average_le : ‖Q x‖ ≤ 1
  norm_gaugeAverage_le : ‖P x‖ ≤ 1
  /-- `Δ'_𝖺` is bounded below. -/
  constraintLaplacian_ge : ∀ y,
    c ^ 2 * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, constraintLaplacianL (D x) (P x) 1 y⟫_𝕜
  /-- `P G'² P^*` is bounded below. -/
  averageInverseSq_ge : ∀ z, c ^ 2 * ‖z‖ ^ 2 ≤
    RCLike.re ⟪z, averageInverseSqL (constraintLaplacianL (D x) (P x) 1) (P x) z⟫_𝕜
  /-- `Δ_𝖺` is bounded below. -/
  landauOperator_ge : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤
    RCLike.re ⟪v, landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1 v⟫_𝕜
  /-- `Q Δ_𝖺⁻¹ Q^*` is bounded below. -/
  averageCovariance_ge : ∀ z, c ^ 2 * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, averageCovarianceL
    (landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1) (Q x) z⟫_𝕜

/-- The bound of the derivative of the map `landauMap` whose square is `Δ_𝖺`. -/
def uniformLandauConst (c K : ℝ) : ℝ :=
  K + (landauDivergenceConst c c 1 K K + K)

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 W] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
  [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] in
private theorem mul_norm_le_of_re_inner {T : X →L[𝕜] W}
    (h : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, (adjoint T ∘L T) v⟫_𝕜) (v : X) :
    c * ‖v‖ ≤ ‖T v‖ := by
  have hv := h v
  rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq, ← mul_pow] at hv
  exact le_of_sq_le_sq hv (norm_nonneg _)

/-- The bound is linear in that of the derivatives of the data. -/
theorem uniformLandauConst_mul (a b : ℝ) :
    uniformLandauConst c (a * b) = uniformLandauConst c a * b := by
  simp only [uniformLandauConst, landauDivergenceConst, gaugeConstraintConst]
  ring

namespace IsUniformLandau

variable (h : IsUniformLandau c K C D Q P x)
include h

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 W]
  [FiniteDimensional 𝕜 Yb] [FiniteDimensional 𝕜 Z] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem mono {K' : ℝ} (hK : K ≤ K') : IsUniformLandau c K' C D Q P x :=
  { h with
    curvature := h.curvature.mono hK
    gradient := h.gradient.mono hK
    average := h.average.mono hK
    gaugeAverage := h.gaugeAverage.mono hK }

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 W]
  [FiniteDimensional 𝕜 Yb] [FiniteDimensional 𝕜 Z] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem mul_norm_le_prodL2 (y : Y) : c * ‖y‖ ≤ ‖(D x).prodL2 (P x) y‖ :=
  mul_norm_le_of_re_inner
    (by simpa only [constraintLaplacianL_one] using h.constraintLaplacian_ge) y

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z]
  [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem mul_norm_le_gaugeConstraint (z : Yb) : c * ‖z‖ ≤ ‖gaugeConstraint (D x) (P x) z‖ :=
  mul_norm_le_of_re_inner (by
    simpa only [averageInverseSqL_constraintLaplacianL_one
      (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_prodL2)] using h.averageInverseSq_ge) z

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem landauOperatorL_eq : landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1 =
    adjoint (landauMap (C x) (D x) (Q x) (P x)) ∘L landauMap (C x) (D x) (Q x) (P x) :=
  landauOperatorL_eq_adjoint_comp_self
    (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_prodL2)
    (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_gaugeConstraint) _ _

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem mul_norm_le_landauMap (v : X) : c * ‖v‖ ≤ ‖landauMap (C x) (D x) (Q x) (P x) v‖ :=
  mul_norm_le_of_re_inner (by simpa only [h.landauOperatorL_eq] using h.landauOperator_ge) v

omit [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem mul_norm_le_dualConstraint (z : Z) :
    c * ‖z‖ ≤ ‖(landauMap (C x) (D x) (Q x) (P x)).dualConstraint (Q x) z‖ :=
  mul_norm_le_of_re_inner (by
    simpa only [h.landauOperatorL_eq, averageCovarianceL_adjoint_comp_self
      (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_landauMap)]
      using h.averageCovariance_ge) z

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
/-- **The derivative of the map whose square is `Δ_𝖺`.** -/
theorem hasFDerivBound_landauMap :
    HasFDerivBound (fun t ↦ landauMap (C t) (D t) (Q t) (P t)) (uniformLandauConst c K) x :=
  h.gradient.landauMap h.gaugeAverage h.norm_gaugeAverage_le h.pos h.mul_norm_le_prodL2 h.pos
    h.mul_norm_le_gaugeConstraint h.curvature h.average

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
/-- Near the point the Landau operator is the square of `landauMap`. -/
theorem eventually_landauOperatorL_eq :
    (fun t ↦ landauOperatorL (adjoint (C t) ∘L C t) (D t) (Q t) (P t) 1 1) =ᶠ[nhds x]
      fun t ↦ adjoint (landauMap (C t) (D t) (Q t) (P t)) ∘L
        landauMap (C t) (D t) (Q t) (P t) := by
  have h₁ := (h.gradient.prodL2 h.gaugeAverage).differentiableAt.continuousAt
  have h₂ := (h.gradient.gaugeConstraint h.gaugeAverage h.norm_gaugeAverage_le h.pos
    h.mul_norm_le_prodL2).differentiableAt.continuousAt
  filter_upwards [h₁.eventually_mem (isOpen_injective.mem_nhds
      (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_prodL2)),
    h₂.eventually_mem (isOpen_injective.mem_nhds
      (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_gaugeConstraint))] with t ht₁ ht₂
  exact landauOperatorL_eq_adjoint_comp_self ht₁ ht₂ _ _

/-! ### The inverses and their derivatives -/

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
/-- **The derivative of `Δ'_𝖺⁻¹`.** -/
theorem hasFDerivBound_ringInverse_constraintLaplacianL :
    HasFDerivBound (fun t ↦ Ring.inverse (constraintLaplacianL (D t) (P t) 1))
      (4 * c⁻¹ ^ 3 * (K + K)) x := by
  simp only [constraintLaplacianL_one]
  exact (h.gradient.prodL2 h.gaugeAverage).ringInverse_adjoint_comp_self h.pos h.mul_norm_le_prodL2

/-- **The derivative of `Δ_𝖺⁻¹`.** -/
theorem hasFDerivBound_ringInverse_landauOperatorL :
    HasFDerivBound (fun t ↦ Ring.inverse
        (landauOperatorL (adjoint (C t) ∘L C t) (D t) (Q t) (P t) 1 1))
      (4 * c⁻¹ ^ 3 * uniformLandauConst c K) x :=
  (h.hasFDerivBound_landauMap.ringInverse_adjoint_comp_self h.pos h.mul_norm_le_landauMap).congr
    (h.eventually_landauOperatorL_eq.fun_comp Ring.inverse)

/-- The derivative of the dual constraint of `Q`. -/
theorem hasFDerivBound_dualConstraint :
    HasFDerivBound (fun t ↦ (landauMap (C t) (D t) (Q t) (P t)).dualConstraint (Q t))
      (2 * c⁻¹ ^ 2 * uniformLandauConst c K + c⁻¹ * K) x :=
  (h.hasFDerivBound_landauMap.dualConstraint h.average h.pos h.mul_norm_le_landauMap
    h.norm_average_le).mono (by rw [mul_one])

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
theorem eventually_injective_landauMap :
    ∀ᶠ t in nhds x, Function.Injective (landauMap (C t) (D t) (Q t) (P t)) :=
  h.hasFDerivBound_landauMap.differentiableAt.continuousAt.eventually_mem
    (isOpen_injective.mem_nhds (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_landauMap))

theorem eventually_injective_dualConstraint : ∀ᶠ t in nhds x, Function.Injective
    ((landauMap (C t) (D t) (Q t) (P t)).dualConstraint (Q t)) :=
  h.hasFDerivBound_dualConstraint.differentiableAt.continuousAt.eventually_mem
    (isOpen_injective.mem_nhds
      (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_dualConstraint))

/-- **The derivative of `(Q Δ_𝖺⁻¹ Q^*)⁻¹`.** -/
theorem hasFDerivBound_ringInverse_averageCovarianceL :
    HasFDerivBound (fun t ↦ Ring.inverse (averageCovarianceL
        (landauOperatorL (adjoint (C t) ∘L C t) (D t) (Q t) (P t) 1 1) (Q t)))
      (4 * c⁻¹ ^ 3 * (2 * c⁻¹ ^ 2 * uniformLandauConst c K + c⁻¹ * K)) x := by
  refine (h.hasFDerivBound_dualConstraint.ringInverse_adjoint_comp_self h.pos
    h.mul_norm_le_dualConstraint).congr ?_
  filter_upwards [h.eventually_landauOperatorL_eq, h.eventually_injective_landauMap] with t h₁ h₂
  rw [h₁, averageCovarianceL_adjoint_comp_self h₂]

/-- **The derivative of the minimiser** `Δ_𝖺⁻¹ Q^* (Q Δ_𝖺⁻¹ Q^*)⁻¹`. -/
theorem hasFDerivBound_minimiserL :
    HasFDerivBound (fun t ↦ minimiserL
        (landauOperatorL (adjoint (C t) ∘L C t) (D t) (Q t) (P t) 1 1) (Q t))
      (2 * c⁻¹ ^ 2 * c⁻¹ * uniformLandauConst c K +
        2 * c⁻¹ * c⁻¹ ^ 2 * (2 * c⁻¹ ^ 2 * uniformLandauConst c K + c⁻¹ * K)) x := by
  refine (h.hasFDerivBound_landauMap.pinv_comp_adjoint_pinv h.hasFDerivBound_dualConstraint h.pos
    h.mul_norm_le_landauMap h.pos h.mul_norm_le_dualConstraint).congr ?_
  filter_upwards [h.eventually_landauOperatorL_eq, h.eventually_injective_landauMap,
    h.eventually_injective_dualConstraint] with t h₁ h₂ h₃
  rw [h₁, minimiserL_adjoint_comp_self h₂ h₃]

/-! ### The norms -/

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem norm_ringInverse_constraintLaplacianL_le :
    ‖Ring.inverse (constraintLaplacianL (D x) (P x) 1)‖ ≤ c⁻¹ * c⁻¹ := by
  rw [ringInverse_constraintLaplacianL_one
    (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_prodL2)]
  exact norm_pinv_comp_adjoint_pinv_le h.pos h.mul_norm_le_prodL2 h.pos h.mul_norm_le_prodL2

omit [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem norm_ringInverse_landauOperatorL_le :
    ‖Ring.inverse (landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1)‖ ≤
      c⁻¹ * c⁻¹ := by
  rw [h.landauOperatorL_eq, ringInverse_adjoint_comp_self
    (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_landauMap)]
  exact norm_pinv_comp_adjoint_pinv_le h.pos h.mul_norm_le_landauMap h.pos h.mul_norm_le_landauMap

omit [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem norm_ringInverse_averageCovarianceL_le :
    ‖Ring.inverse (averageCovarianceL
      (landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1) (Q x))‖ ≤ c⁻¹ * c⁻¹ := by
  rw [h.landauOperatorL_eq, averageCovarianceL_adjoint_comp_self
      (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_landauMap),
    ringInverse_adjoint_comp_self
      (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_dualConstraint)]
  exact norm_pinv_comp_adjoint_pinv_le h.pos h.mul_norm_le_dualConstraint h.pos
    h.mul_norm_le_dualConstraint

omit [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
theorem norm_minimiserL_le :
    ‖minimiserL (landauOperatorL (adjoint (C x) ∘L C x) (D x) (Q x) (P x) 1 1) (Q x)‖ ≤
      c⁻¹ * c⁻¹ := by
  rw [h.landauOperatorL_eq, minimiserL_adjoint_comp_self
    (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_landauMap)
    (injective_of_forall_mul_norm_le h.pos h.mul_norm_le_dualConstraint)]
  exact norm_pinv_comp_adjoint_pinv_le h.pos h.mul_norm_le_landauMap h.pos
    h.mul_norm_le_dualConstraint

end IsUniformLandau

end CoreLean.WilsonLoop
