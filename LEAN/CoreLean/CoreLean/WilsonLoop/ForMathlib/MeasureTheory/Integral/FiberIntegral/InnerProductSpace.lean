module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormDet
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Determinant
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.FiberIntegral

@[expose] public section

/-!
# Fibre measures on inner product spaces: the factor `det(T T^*)^{-1/2}`

[WL] (`eq:gaussian-normalisation`) leaves the measures implicit.  For the volumes of
finite-dimensional real inner product spaces, the δ-function of a surjective linear map
`T : E →ₗ[ℝ] F`, normalised by the disintegration of the volume of `E` along `T`
(`LinearMap.fiberMeasure`), carries the factor `det(T T^*)^{-1/2}`: the fibre measure on
`T⁻¹(y)` is `det(T T^*)^{-1/2}` times the image of the volume of the inner product space `ker T`
under `z ↦ z + x₀`, for any `x₀` with `T x₀ = y`
(`LinearMap.fiberMeasure_eq_inv_sqrt_det_smul_map`), so that

`∫ δ(Tx − y) f(x) dx = det(T T^*)^{-1/2} ∫_{ker T} f(z + x₀) dz`

(`LinearMap.fiberIntegral_eq_inv_sqrt_det_smul_integral`).  By `LinearMap.sqrt_det_comp_adjoint`,
`√det(T T^*)` is Mathlib's norm determinant of `T^*`.

## Main statements

* `LinearMap.fiberMeasure_eq_inv_sqrt_det_smul_map`,
  `LinearMap.fiberIntegral_eq_inv_sqrt_det_smul_integral`.

## Implementation notes

The factor is computed by integrating `e^{-‖x‖²/2}` in two ways: directly, and through the
disintegration `LinearMap.integral_fiberIntegral` in the chart `(z, y) ↦ z + T^*(T T^*)^{-1} y`,
whose two parts are orthogonal.

## References

* [WL] `eq:gaussian-normalisation`.
-/

open MeasureTheory Measure Function Real Module
open scoped RealInnerProductSpace

noncomputable section

namespace LinearMap

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T : E →ₗ[ℝ] F}

/-- The right inverse `T^* (T T^*)^{-1}` of `T`; for `T` surjective, its range is orthogonal to
`ker T`. -/
def adjointRightInverse (T : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  T.adjoint ∘ₗ Ring.inverse (T ∘ₗ T.adjoint)

private theorem comp_ringInverse_apply (hT : Surjective T) (y : F) :
    (T ∘ₗ T.adjoint) (Ring.inverse (T ∘ₗ T.adjoint) y) = y :=
  congr($(Ring.mul_inverse_cancel _ (isUnit_self_comp_adjoint hT)) y)

private theorem comp_adjointRightInverse (hT : Surjective T) :
    T ∘ₗ adjointRightInverse T = id := by
  refine LinearMap.ext fun y ↦ ?_
  rw [comp_apply, id_apply]
  exact comp_ringInverse_apply hT y

/-- `‖T^* (T T^*)^{-1} y‖² = ⟪y, (T T^*)^{-1} y⟫`. -/
private theorem norm_adjointRightInverse_sq (hT : Surjective T) (y : F) :
    ‖adjointRightInverse T y‖ ^ 2 = ⟪y, Ring.inverse (T ∘ₗ T.adjoint) y⟫ := by
  have h := T.adjoint.apply_norm_sq_eq_inner_adjoint_right (Ring.inverse (T ∘ₗ T.adjoint) y)
  rw [adjoint_adjoint, comp_ringInverse_apply hT, RCLike.re_to_real, real_inner_comm] at h
  exact h

/-- The inverse of `T T^*` is positive. -/
private theorem isPositive_ringInverse (hT : Surjective T) :
    (Ring.inverse (T ∘ₗ T.adjoint)).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun y ↦ ?_⟩
  · conv_lhs => rw [← comp_ringInverse_apply hT y]
    rw [← (isPositive_self_comp_adjoint T).isSymmetric, comp_ringInverse_apply hT]
  · simp [real_inner_comm, ← norm_adjointRightInverse_sq hT]

private theorem det_ringInverse (hT : Surjective T) :
    LinearMap.det (Ring.inverse (T ∘ₗ T.adjoint)) = (LinearMap.det (T ∘ₗ T.adjoint))⁻¹ :=
  have h : Ring.inverse (T ∘ₗ T.adjoint) ∘ₗ (T ∘ₗ T.adjoint) = id :=
    Ring.inverse_mul_cancel _ (isUnit_self_comp_adjoint hT)
  eq_inv_of_mul_eq_one_left (by rw [← LinearMap.det_comp, h, LinearMap.det_id])

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- `∫ e^{-‖v‖²/2} dv = (2π)^{dim V / 2}`: the case `A = id` of
`LinearMap.IsPositive.integral_exp_neg_inner_div_two`. -/
private theorem integral_exp_neg_half_mul_norm_sq (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    ∫ v : V, exp (-(1 / 2) * ‖v‖ ^ 2) = (2 * π) ^ ((finrank ℝ V : ℝ) / 2) := by
  simpa [real_inner_self_eq_norm_sq, neg_div, div_eq_inv_mul, mul_comm] using
    (LinearMap.isPositive_id (𝕜 := ℝ) (E := V)).integral_exp_neg_inner_div_two isUnit_one

omit [MeasurableSpace E] [BorelSpace E] in
/-- `∫ e^{-‖T^*(T T^*)^{-1} y‖²/2} dy = (2π)^{dim F / 2} √det(T T^*)`. -/
private theorem integral_exp_neg_half_mul_norm_adjointRightInverse_sq (hT : Surjective T) :
    ∫ y : F, exp (-(1 / 2) * ‖adjointRightInverse T y‖ ^ 2) =
      (2 * π) ^ ((finrank ℝ F : ℝ) / 2) * √(LinearMap.det (T ∘ₗ T.adjoint)) := by
  have h : ∀ y, -(1 / 2) * ‖adjointRightInverse T y‖ ^ 2 =
      -⟪y, Ring.inverse (T ∘ₗ T.adjoint) y⟫ / 2 := fun y ↦ by
    rw [norm_adjointRightInverse_sq hT]
    ring
  simp_rw [h]
  rw [(isPositive_ringInverse hT).integral_exp_neg_inner_div_two
      (isUnit_ringInverse.2 (isUnit_self_comp_adjoint hT)),
    det_ringInverse hT, sqrt_inv, div_inv_eq_mul]

/-- **The Haar scalar factor of the chart `(z, y) ↦ z + T^*(T T^*)^{-1} y`** of `E` is
`det(T T^*)^{-1/2}`: integrate `e^{-‖x‖²/2}` directly and through the disintegration in this chart,
whose two parts are orthogonal. -/
private theorem addHaarScalarFactor_fiberChart_adjointRightInverse (hT : Surjective T) :
    ((T.fiberChart _ (comp_adjointRightInverse hT)).toContinuousLinearEquiv.toContinuousAddEquiv
      |>.addHaarScalarFactor (volume.prod volume) volume : ℝ) =
        (√(LinearMap.det (T ∘ₗ T.adjoint)))⁻¹ := by
  have hs := comp_adjointRightInverse hT
  generalize hc : ((T.fiberChart _ hs).toContinuousLinearEquiv.toContinuousAddEquiv
    |>.addHaarScalarFactor (volume.prod volume) volume : ℝ) = c
  let g : E → ℝ := fun x ↦ exp (-(1 / 2) * ‖x‖ ^ 2)
  -- `z ∈ ker T` is orthogonal to `T^* (T T^*)^{-1} y ∈ range T^*`
  have horth (z : ker T) (y : F) :
      g (z + adjointRightInverse T y) = g z * exp (-(1 / 2) * ‖adjointRightInverse T y‖ ^ 2) := by
    simp only [g]
    rw [← exp_add, norm_add_sq_real, Submodule.norm_coe, adjointRightInverse, comp_apply,
      adjoint_inner_right, mem_ker.1 z.2, inner_zero_left, mul_zero, add_zero, mul_add]
  have hker : ∫ z : ker T, g z = (2 * π) ^ ((finrank ℝ (ker T) : ℝ) / 2) :=
    integral_exp_neg_half_mul_norm_sq _
  -- the fibre integral of `g` in the chart
  have hfib (y : F) : T.fiberIntegral g y =
      c * ((2 * π) ^ ((finrank ℝ (ker T) : ℝ) / 2) *
        exp (-(1 / 2) * ‖adjointRightInverse T y‖ ^ 2)) := by
    rw [fiberIntegral_eq_fiberChart volume volume _ hs volume, smul_eq_mul, hc]
    simp_rw [horth]
    rw [integral_mul_const, hker]
  have hdim : (2 * π) ^ ((finrank ℝ E : ℝ) / 2) =
      (2 * π) ^ ((finrank ℝ (ker T) : ℝ) / 2) * (2 * π) ^ ((finrank ℝ F : ℝ) / 2) := by
    have h := T.finrank_range_add_finrank_ker
    rw [range_eq_top.2 hT, finrank_top] at h
    rw [← rpow_add (by positivity), ← add_div, ← h, Nat.cast_add, add_comm]
  have hint : Integrable g := Integrable.of_integral_ne_zero
    (by rw [integral_exp_neg_half_mul_norm_sq]; positivity)
  -- the disintegration of `∫ g`
  have key : c * ((2 * π) ^ ((finrank ℝ (ker T) : ℝ) / 2) *
      ((2 * π) ^ ((finrank ℝ F : ℝ) / 2) * √(LinearMap.det (T ∘ₗ T.adjoint)))) =
      (2 * π) ^ ((finrank ℝ E : ℝ) / 2) := calc
    _ = ∫ y, c * ((2 * π) ^ ((finrank ℝ (ker T) : ℝ) / 2) *
        exp (-(1 / 2) * ‖adjointRightInverse T y‖ ^ 2)) := by
      rw [integral_const_mul, integral_const_mul,
        integral_exp_neg_half_mul_norm_adjointRightInverse_sq hT]
    _ = ∫ y, T.fiberIntegral g y := by simp_rw [hfib]
    _ = ∫ x, g x := by exact integral_fiberIntegral volume volume hT hint
    _ = _ := integral_exp_neg_half_mul_norm_sq E
  rw [hdim] at key
  have hAB : (2 * π) ^ ((finrank ℝ (ker T) : ℝ) / 2) * (2 * π) ^ ((finrank ℝ F : ℝ) / 2) ≠ 0 := by
    positivity
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hAB (by linear_combination key))

/-- **The fibre measure on inner product spaces** ([WL] `eq:gaussian-normalisation`, for the
volumes): for `T` surjective and any `x₀` with `T x₀ = y`, the fibre measure on `T⁻¹(y)` is
`det(T T^*)^{-1/2}` times the image of the volume of `ker T` under `z ↦ z + x₀`. -/
theorem fiberMeasure_eq_inv_sqrt_det_smul_map (hT : Surjective T) {x₀ : E} {y : F}
    (hx₀ : T x₀ = y) :
    T.fiberMeasure y = ENNReal.ofReal (√(LinearMap.det (T ∘ₗ T.adjoint)))⁻¹ •
      volume.map fun z : ker T ↦ (z : E) + x₀ := by
  have hs := comp_adjointRightInverse hT
  -- the translation from `s y` to `x₀` along `ker T`
  have hd : adjointRightInverse T y - x₀ ∈ ker T :=
    mem_ker.2 (by rw [map_sub, ← hx₀]; exact sub_eq_zero.2 congr($hs (T x₀)))
  have htr : (fun z : ker T ↦ (z : E) + adjointRightInverse T y) =
      (fun z : ker T ↦ (z : E) + x₀) ∘ (· + ⟨_, hd⟩) := by
    funext z
    simp [add_assoc]
  rw [fiberMeasure_eq_fiberChart volume volume _ hs volume, htr,
    ← Measure.map_map (g := fun z : ker T ↦ (z : E) + x₀) (by fun_prop)
      (measurable_add_const _), map_add_right_eq_self,
    ← addHaarScalarFactor_fiberChart_adjointRightInverse hT, ENNReal.ofReal_coe_nnreal,
    ENNReal.smul_def]

/-- **The fibre integral on inner product spaces** ([WL] `eq:gaussian-normalisation`, for the
volumes): for `T` surjective and any `x₀` with `T x₀ = y`,
`∫ δ(Tx − y) f(x) dx = det(T T^*)^{-1/2} ∫_{ker T} f(z + x₀) dz`. -/
theorem fiberIntegral_eq_inv_sqrt_det_smul_integral (hT : Surjective T) {x₀ : E} {y : F}
    (hx₀ : T x₀ = y) (f : E → G) :
    T.fiberIntegral f y = (√(LinearMap.det (T ∘ₗ T.adjoint)))⁻¹ • ∫ z : ker T, f (z + x₀) := by
  have hemb : MeasurableEmbedding fun z : ker T ↦ (z : E) + x₀ :=
    ((Homeomorph.addRight x₀).isClosedEmbedding.comp
      (ker T).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal).measurableEmbedding
  rw [fiberIntegral_def, fiberMeasure_eq_inv_sqrt_det_smul_map hT hx₀, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), hemb.integral_map]

end LinearMap
