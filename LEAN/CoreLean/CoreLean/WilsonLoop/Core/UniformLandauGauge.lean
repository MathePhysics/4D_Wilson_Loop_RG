module

public import CoreLean.WilsonLoop.Core.UniformLandau

/-!
# Uniform bounds of the gauge parameter and of the slice of the Landau gauge

Core `def:landau-operators`(i), (iii) uses, besides `Δ_𝖺` and its minimiser, the gauge parameter
`λ_A = G' R D^* A`, `G' = (D^* D + P^* P)⁻¹`, `R = 1 - G' P^* (P G'² P^*)⁻¹ P G'`, and the operator
`𝒫 = 1 - D λ`.  The factor `D` is not bounded uniformly in the spacing of the lattice, but `λ` and
`D λ` are, with their derivatives in the momentum: they are regular factors of the one-loop
integrands of Supplement `S-prop:current-terms`(d).  As in `Core/UniformLandau.lean` the bounds use
only the lower bounds of `IsUniformLandau`.  With `B = (D, P)`, `S = G' P^*`,
`G' D^* = B⁺ ι₁` and `D = ι₁^* B`,
`λ = B⁺ T`, `D λ = ι₁^* (B B⁺) T`, `T = ι₁ - (B⁺)^* (S⁺)^* P B⁺ ι₁`,
and `B B⁺` is a projection.

## Main definitions

* `CoreLean.WilsonLoop.landauGaugeParameterL D P a`: the operator `G' R D^*`.
* `CoreLean.WilsonLoop.landauGaugeFactorL D P`: the operator `T`.

## Main statements

* `landauGaugeParameterL_one`, `comp_landauGaugeParameterL_one`: the two factorisations.
* `IsUniformLandau.norm_landauGaugeParameterL_le`, `.hasFDerivBound_landauGaugeParameterL`: `λ` and
  its derivative.
* `IsUniformLandau.norm_comp_landauGaugeParameterL_le`,
  `.hasFDerivBound_comp_landauGaugeParameterL`: `D λ` and its derivative.

## References

Core `def:landau-operators`(i), (iii); Supplement `S-prop:current-terms`(d), `S-lem:coercive-step`.
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

section Algebra

variable {𝕜 X Y Yb : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Yb] [InnerProductSpace 𝕜 Yb] [CompleteSpace Yb]

/-- **The gauge parameter `λ = G' R D^*` of the Landau gauge** (Core `def:landau-operators`(i)) as a
continuous linear map, named like the linear map `landauGaugeParameter`. It is not the gauge
parameter `φ = (D^* D)⁻¹ D^*` of Supplement `S-lem:gauge-parameter`. -/
def landauGaugeParameterL (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb) (a : ℝ) : X →L[𝕜] Y :=
  Ring.inverse (constraintLaplacianL D P a) ∘L landauProjectionL D P a ∘L adjoint D

/-- **`λ` in other units**: with `D` and `P` multiplied by `r` and `c`, `c² = r² a`, it is
`r⁻¹ λ`. -/
theorem landauGaugeParameterL_smul_smul (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb) {r c a : ℝ} (hr : r ≠ 0)
    (hc0 : c ≠ 0) (hc : c ^ 2 = r ^ 2 * a) :
    landauGaugeParameterL ((r : 𝕜) • D) ((c : 𝕜) • P) 1 =
      ((r⁻¹ : ℝ) : 𝕜) • landauGaugeParameterL D P a := by
  have hr' : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hr
  rw [landauGaugeParameterL, landauGaugeParameterL, landauProjectionL_smul_smul D P hr hc0 hc,
    constraintLaplacianL_smul_smul D P hc, map_smulₛₗ, RCLike.conj_ofReal,
    Ring.inverse_smul (RCLike.ofReal_ne_zero.2 (pow_ne_zero 2 hr))]
  simp only [smul_comp, comp_smul, smul_smul]
  congr 1
  push_cast
  field_simp

variable [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb]

/-- **The common factor `T = ι₁ - (B⁺)^* (S⁺)^* P B⁺ ι₁`** of the gauge parameter `λ = B⁺ T` and of
`D λ = ι₁^* (B B⁺) T`, for `B = (D, P)` and `S = G' P^*`. -/
def landauGaugeFactorL (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb) : X →L[𝕜] WithLp 2 (X × Yb) :=
  inlL2 𝕜 X Yb - adjoint (D.prodL2 P).pinv ∘L adjoint (gaugeConstraint D P).pinv ∘L P ∘L
    (D.prodL2 P).pinv ∘L inlL2 𝕜 X Yb

variable {D : Y →L[𝕜] X} {P : Y →L[𝕜] Yb} (hi : Function.Injective (D.prodL2 P))
  (hS : Function.Injective (gaugeConstraint D P))
include hi hS

/-- `λ = B⁺ T`. -/
theorem landauGaugeParameterL_one :
    landauGaugeParameterL D P 1 = (D.prodL2 P).pinv ∘L landauGaugeFactorL D P := by
  have h : adjoint (D.prodL2 P).pinv ∘L adjoint D =
      adjoint (D.prodL2 P).pinv ∘L (adjoint (D.prodL2 P) ∘L inlL2 𝕜 X Yb) := by
    rw [adjoint_prodL2_comp_inlL2]
  have h' : (D.prodL2 P).pinv ∘L adjoint (D.prodL2 P).pinv ∘L adjoint D =
      (D.prodL2 P).pinv ∘L inlL2 𝕜 X Yb := by
    conv_rhs => rw [pinv_eq_ringInverse_comp_adjoint hi, comp_assoc, adjoint_prodL2_comp_inlL2,
      ringInverse_adjoint_comp_self hi, comp_assoc]
  rw [landauGaugeParameterL, landauProjectionL_comp_adjoint hi hS, landauDivergence,
    landauGaugeFactorL,
    ringInverse_constraintLaplacianL_one hi, comp_sub, comp_sub, comp_assoc, h', comp_assoc]

/-- `D λ = ι₁^* (B B⁺) T`. -/
theorem comp_landauGaugeParameterL_one :
    D ∘L landauGaugeParameterL D P 1 =
      adjoint (inlL2 𝕜 X Yb) ∘L (D.prodL2 P ∘L (D.prodL2 P).pinv) ∘L landauGaugeFactorL D P := by
  have h : adjoint (inlL2 𝕜 X Yb) ∘L D.prodL2 P = D := by
    rw [← adjoint_adjoint (D.prodL2 P), ← adjoint_comp, adjoint_prodL2_comp_inlL2, adjoint_adjoint]
  rw [landauGaugeParameterL_one hi hS, comp_assoc, ← comp_assoc, ← comp_assoc, h, comp_assoc]

end Algebra

/-! ### The change of the phases -/

/-- **The change of the phases respects the gauge parameter.** -/
theorem phaseTwist_landauGaugeParameterL {V V₀ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [CompleteSpace V₀] {D₁ D₂ D₃ : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃] {φ₁ : D₁ → StrongDual ℝ V} {φ₂ : D₂ → StrongDual ℝ V}
    {φ₃ : D₃ → StrongDual ℝ V} {D : V → PiLp 2 (fun _ : D₁ ↦ V₀) →L[ℂ] PiLp 2 fun _ : D₂ ↦ V₀}
    {P : V → PiLp 2 (fun _ : D₁ ↦ V₀) →L[ℂ] PiLp 2 fun _ : D₃ ↦ V₀} (a : ℝ) :
    phaseTwist φ₁ φ₂ (fun p ↦ landauGaugeParameterL (D p) (P p) a) =
      fun p ↦ landauGaugeParameterL (phaseTwist φ₂ φ₁ D p) (phaseTwist φ₃ φ₁ P p) a := by
  simp only [landauGaugeParameterL]
  rw [phaseTwist_comp (φ' := φ₁), phaseTwist_comp (φ' := φ₁), phaseTwist_adjoint,
    phaseTwist_ringInverse, phaseTwist_landauProjectionL (φ₂ := φ₂) (φ₃ := φ₃),
    phaseTwist_constraintLaplacianL (φ₂ := φ₂) (φ₃ := φ₃)]

/-! ### The bounds -/

/-- The bound of the derivative of `landauGaugeFactorL`. -/
def landauGaugeFactorConst (c K : ℝ) : ℝ :=
  c⁻¹ * (c⁻¹ * (2 * c⁻¹ ^ 2 * (K + K) + K * c⁻¹) +
    2 * c⁻¹ ^ 2 * gaugeConstraintConst c 1 K K * c⁻¹) + 2 * c⁻¹ ^ 2 * (K + K) * c⁻¹ ^ 2

theorem landauGaugeFactorConst_mul (c a b : ℝ) :
    landauGaugeFactorConst c (a * b) = landauGaugeFactorConst c a * b := by
  simp only [landauGaugeFactorConst, gaugeConstraintConst]
  ring

variable {𝕜 X W Y Yb Z V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Yb] [InnerProductSpace 𝕜 Yb] [FiniteDimensional 𝕜 Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]
  [NormedSpace ℝ Yb] [IsScalarTower ℝ 𝕜 Yb]
  [NormedSpace ℝ Z] [IsScalarTower ℝ 𝕜 Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C : V → X →L[𝕜] W} {D : V → Y →L[𝕜] X} {Q : V → X →L[𝕜] Z} {P : V → Y →L[𝕜] Yb} {x : V}
  {c K : ℝ}

namespace IsUniformLandau

variable (h : IsUniformLandau c K C D Q P x)
include h

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb] in
theorem injective_prodL2 : Function.Injective ((D x).prodL2 (P x)) :=
  injective_of_forall_mul_norm_le h.pos h.mul_norm_le_prodL2

theorem injective_gaugeConstraint : Function.Injective (gaugeConstraint (D x) (P x)) :=
  injective_of_forall_mul_norm_le h.pos h.mul_norm_le_gaugeConstraint

theorem norm_landauGaugeFactorL_le : ‖landauGaugeFactorL (D x) (P x)‖ ≤ 1 + c⁻¹ ^ 3 := by
  have hc := inv_nonneg.2 h.pos.le
  have h₁ : ‖((D x).prodL2 (P x)).pinv ∘L inlL2 𝕜 X Yb‖ ≤ c⁻¹ * 1 :=
    (opNorm_comp_le _ _).trans (mul_le_mul (norm_pinv_le h.pos h.mul_norm_le_prodL2)
      norm_inlL2_le (norm_nonneg _) hc)
  have h₂ := (opNorm_comp_le (P x) _).trans
    (mul_le_mul h.norm_gaugeAverage_le h₁ (norm_nonneg _) zero_le_one)
  have h₃ := (opNorm_comp_le (adjoint (gaugeConstraint (D x) (P x)).pinv) _).trans
    (mul_le_mul (norm_adjoint_pinv_le h.pos h.mul_norm_le_gaugeConstraint) h₂ (norm_nonneg _) hc)
  have h₄ := (opNorm_comp_le (adjoint ((D x).prodL2 (P x)).pinv) _).trans
    (mul_le_mul (norm_adjoint_pinv_le h.pos h.mul_norm_le_prodL2) h₃ (norm_nonneg _) hc)
  exact (norm_sub_le _ _).trans (add_le_add norm_inlL2_le (h₄.trans_eq (by ring)))

/-- **The gauge parameter is bounded.** -/
theorem norm_landauGaugeParameterL_le :
    ‖landauGaugeParameterL (D x) (P x) 1‖ ≤ c⁻¹ * (1 + c⁻¹ ^ 3) := by
  rw [landauGaugeParameterL_one h.injective_prodL2 h.injective_gaugeConstraint]
  exact (opNorm_comp_le _ _).trans (mul_le_mul (norm_pinv_le h.pos h.mul_norm_le_prodL2)
    h.norm_landauGaugeFactorL_le (norm_nonneg _) (inv_nonneg.2 h.pos.le))

/-- **`D λ` is bounded.** -/
theorem norm_comp_landauGaugeParameterL_le :
    ‖D x ∘L landauGaugeParameterL (D x) (P x) 1‖ ≤ 1 + c⁻¹ ^ 3 := by
  rw [comp_landauGaugeParameterL_one h.injective_prodL2 h.injective_gaugeConstraint]
  have h₁ := (opNorm_comp_le ((D x).prodL2 (P x) ∘L ((D x).prodL2 (P x)).pinv) _).trans
    (mul_le_mul (norm_comp_pinv_le _) h.norm_landauGaugeFactorL_le (norm_nonneg _) zero_le_one)
  refine (opNorm_comp_le _ _).trans ((mul_le_mul ?_ h₁ (norm_nonneg _) zero_le_one).trans_eq ?_)
  · rw [LinearIsometryEquiv.norm_map]
    exact norm_inlL2_le
  · ring

variable [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]

/-- The derivative of the common factor `T`. -/
theorem hasFDerivBound_landauGaugeFactorL :
    HasFDerivBound (fun t ↦ landauGaugeFactorL (D t) (P t)) (landauGaugeFactorConst c K)
      x := by
  have hc := inv_nonneg.2 h.pos.le
  have hB := (h.gradient.prodL2 h.gaugeAverage).pinv h.pos h.mul_norm_le_prodL2
  have hS := ((h.gradient.gaugeConstraint h.gaugeAverage h.norm_gaugeAverage_le h.pos
    h.mul_norm_le_prodL2).pinv h.pos h.mul_norm_le_gaugeConstraint).adjoint
  have h₁ := hB.clm_comp (HasFDerivBound.const (inlL2 𝕜 X Yb) x)
    (norm_pinv_le h.pos h.mul_norm_le_prodL2) norm_inlL2_le
  have n₁ : ‖((D x).prodL2 (P x)).pinv ∘L inlL2 𝕜 X Yb‖ ≤ c⁻¹ :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (norm_pinv_le h.pos h.mul_norm_le_prodL2)
      norm_inlL2_le (norm_nonneg _) hc).trans_eq (mul_one _))
  have h₂ := h.gaugeAverage.clm_comp h₁ h.norm_gaugeAverage_le n₁
  have n₂ := (opNorm_comp_le (P x) _).trans
    (mul_le_mul h.norm_gaugeAverage_le n₁ (norm_nonneg _) zero_le_one)
  have h₃ := hS.clm_comp h₂ (norm_adjoint_pinv_le h.pos h.mul_norm_le_gaugeConstraint) n₂
  have n₃ := (opNorm_comp_le (adjoint (gaugeConstraint (D x) (P x)).pinv) _).trans
    (mul_le_mul (norm_adjoint_pinv_le h.pos h.mul_norm_le_gaugeConstraint) n₂ (norm_nonneg _) hc)
  have h₄ := hB.adjoint.clm_comp h₃ (norm_adjoint_pinv_le h.pos h.mul_norm_le_prodL2) n₃
  refine ((HasFDerivBound.const (inlL2 𝕜 X Yb) x).sub h₄).mono (le_of_eq ?_)
  rw [landauGaugeFactorConst]
  ring

theorem eventually_injective_prodL2_and_gaugeConstraint :
    ∀ᶠ t in nhds x, Function.Injective ((D t).prodL2 (P t)) ∧
      Function.Injective (gaugeConstraint (D t) (P t)) :=
  ((h.gradient.prodL2 h.gaugeAverage).differentiableAt.continuousAt.eventually_mem
    (isOpen_injective.mem_nhds h.injective_prodL2)).and
  ((h.gradient.gaugeConstraint h.gaugeAverage h.norm_gaugeAverage_le h.pos
    h.mul_norm_le_prodL2).differentiableAt.continuousAt.eventually_mem
      (isOpen_injective.mem_nhds h.injective_gaugeConstraint))

/-- **The derivative of the gauge parameter.** -/
theorem hasFDerivBound_landauGaugeParameterL :
    HasFDerivBound (fun t ↦ landauGaugeParameterL (D t) (P t) 1)
      (c⁻¹ * landauGaugeFactorConst c K + 2 * c⁻¹ ^ 2 * (K + K) * (1 + c⁻¹ ^ 3)) x := by
  refine (((h.gradient.prodL2 h.gaugeAverage).pinv h.pos h.mul_norm_le_prodL2).clm_comp
    h.hasFDerivBound_landauGaugeFactorL (norm_pinv_le h.pos h.mul_norm_le_prodL2)
      h.norm_landauGaugeFactorL_le).congr ?_
  filter_upwards [h.eventually_injective_prodL2_and_gaugeConstraint] with t ht
  exact landauGaugeParameterL_one ht.1 ht.2

/-- **The derivative of `D λ`.** -/
theorem hasFDerivBound_comp_landauGaugeParameterL :
    HasFDerivBound (fun t ↦ D t ∘L landauGaugeParameterL (D t) (P t) 1)
      (landauGaugeFactorConst c K + 2 * c⁻¹ * (K + K) * (1 + c⁻¹ ^ 3)) x := by
  have hB := h.gradient.prodL2 h.gaugeAverage
  have hE : HasFDerivBound (fun t ↦ (D t).prodL2 (P t) ∘L ((D t).prodL2 (P t)).pinv)
      (2 * c⁻¹ * (K + K)) x :=
    .of_forall_norm_le (mul_nonneg (by have := h.pos; positivity) hB.nonneg)
      (hB.differentiableAt.hasFDerivAt.comp_pinv h.injective_prodL2).differentiableAt fun v ↦ by
        refine (norm_fderiv_comp_pinv_le h.pos hB.differentiableAt h.mul_norm_le_prodL2 v).trans ?_
        rw [mul_assoc _ (K + K)]
        exact mul_le_mul_of_nonneg_left (hB.norm_fderiv_apply_le v)
          (by have := h.pos; positivity)
  have h₁ := hE.clm_comp h.hasFDerivBound_landauGaugeFactorL (norm_comp_pinv_le _)
    h.norm_landauGaugeFactorL_le
  have n₁ := (opNorm_comp_le ((D x).prodL2 (P x) ∘L ((D x).prodL2 (P x)).pinv) _).trans
    (mul_le_mul (norm_comp_pinv_le _) h.norm_landauGaugeFactorL_le (norm_nonneg _) zero_le_one)
  have hι : ‖adjoint (inlL2 𝕜 X Yb)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_inlL2_le
  refine (((HasFDerivBound.const (adjoint (inlL2 𝕜 X Yb)) x).clm_comp h₁ hι n₁).congr ?_).mono
    (le_of_eq (by ring))
  filter_upwards [h.eventually_injective_prodL2_and_gaugeConstraint] with t ht
  exact comp_landauGaugeParameterL_one ht.1 ht.2

end IsUniformLandau

end CoreLean.WilsonLoop
