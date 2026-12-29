module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj

/-!
# The constrained minimiser under an isometry of the values and scalings

The minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` of a form under a linear constraint does not see a scaling of
the form or of the transpose, and an isometry of the values of the constraint only relabels its
argument.

## Main statements

* `LinearMap.constrainedMinimiser_isometry_comp`: `H_{T, e Q} e = H_{T, Q}`.
* `LinearMap.comp_ringInverse_eq_constrainedMinimiser`: the scalings.
* `LinearMap.constrainedMinimiser_smul_right`: the minimiser for a multiple of the constraint.
-/

@[expose] public section

open scoped Ring

namespace LinearMap

variable {E F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']

/-- **An isometry of the values of the constraint relabels the argument of the constrained
minimiser.** -/
theorem constrainedMinimiser_isometry_comp (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F) (e : F ≃ₗᵢ[ℝ] F') :
    constrainedMinimiser T (e.toLinearEquiv.toLinearMap ∘ₗ Q) ∘ₗ e.toLinearEquiv.toLinearMap =
      constrainedMinimiser T Q := by
  have he : (e.toLinearEquiv.toLinearMap ∘ₗ Q).adjoint =
      Q.adjoint ∘ₗ e.symm.toLinearEquiv.toLinearMap := by
    rw [LinearMap.adjoint_comp]
    congr 1
    exact LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
      rw [LinearMap.adjoint_inner_left]
      exact (e.symm.inner_map_map x (e y)).symm.trans (by simp)
  have h : T.blockFormInverse (e.toLinearEquiv.toLinearMap ∘ₗ Q) =
      e.toLinearEquiv.conj (T.blockFormInverse Q) := by
    rw [blockFormInverse, blockFormInverse, ← LinearEquiv.ringInverse_conj, averageCovariance,
      averageCovariance, he]
    rfl
  rw [constrainedMinimiser, constrainedMinimiser, h, he]
  exact LinearMap.ext fun x ↦ by simp [LinearEquiv.conj_apply]

/-- **The constrained minimiser does not see a scaling of the inverse form and of the
transpose.** -/
theorem comp_ringInverse_eq_constrainedMinimiser {T : E →ₗ[ℝ] E} {Q : E →ₗ[ℝ] F}
    {G : E →ₗ[ℝ] E} {Qs : F →ₗ[ℝ] E} {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hG : G = a • T⁻¹ʳ)
    (hQs : Qs = c • Q.adjoint) :
    G ∘ₗ Qs ∘ₗ (Q ∘ₗ G ∘ₗ Qs)⁻¹ʳ = constrainedMinimiser T Q := by
  subst hG hQs
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
  rw [Ring.inverse_smul (mul_ne_zero hc ha)]
  simp only [LinearMap.comp_smul, smul_smul]
  rw [mul_inv_cancel₀ (mul_ne_zero hc ha), one_smul]
  rfl

/-- **The constrained minimiser for a multiple of the constraint** is the inverse multiple. -/
theorem constrainedMinimiser_smul_right {c : ℝ} (hc : c ≠ 0) (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F) :
    constrainedMinimiser T (c • Q) = c⁻¹ • constrainedMinimiser T Q := by
  have h : T.averageCovariance (c • Q) = (c ^ 2) • T.averageCovariance Q := by
    simp only [averageCovariance, map_smulₛₗ, comp_smul, smul_comp, smul_smul, conj_trivial,
      pow_two]
  rw [constrainedMinimiser, constrainedMinimiser, blockFormInverse, h,
    Ring.inverse_smul (pow_ne_zero 2 hc), map_smulₛₗ, blockFormInverse]
  simp only [comp_smul, smul_comp, smul_smul, conj_trivial]
  congr 1
  field_simp

end LinearMap
