module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The derivatives of a family of operators from its matrix elements

For a family `F` of operators into a real inner product space the matrix elements of the first and
of the second derivative are the derivatives of the matrix elements `x ↦ ⟪F x v, w⟫`.  So the
derivatives of `F` can be read off from those of its matrix elements, where `F` is known to be
regular.

## Main statements

* `fderiv_inner_clm_apply`, `fderiv_fderiv_inner_clm_apply`: the derivatives of the matrix elements.
* `fderiv_eq_of_inner`, `fderiv_fderiv_eq_of_inner`: an operator with the matrix elements of the
  first (second) derivative is the derivative.
-/

@[expose] public section

open scoped InnerProductSpace

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : X → V →L[ℝ] W} {x₀ x y : X} {M : V →L[ℝ] W}

/-- The matrix element of an operator, as a linear form. -/
private noncomputable def innerApplyL (v : V) (w : W) : (V →L[ℝ] W) →L[ℝ] ℝ :=
  innerSL ℝ w ∘L ContinuousLinearMap.apply ℝ W v

private theorem innerApplyL_apply (v : V) (w : W) (T : V →L[ℝ] W) :
    innerApplyL v w T = ⟪T v, w⟫_ℝ :=
  real_inner_comm _ _

/-- **The derivative of a matrix element of a family of operators.** -/
theorem fderiv_inner_clm_apply (hF : DifferentiableAt ℝ F x₀) (v : V) (w : W) (x : X) :
    fderiv ℝ (fun z ↦ ⟪F z v, w⟫_ℝ) x₀ x = ⟪fderiv ℝ F x₀ x v, w⟫_ℝ := by
  simpa only [innerApplyL_apply] using (innerApplyL v w).fderiv_comp_left_apply hF x

/-- **The second derivative of a matrix element of a family of operators.** -/
theorem fderiv_fderiv_inner_clm_apply (hF : ContDiffAt ℝ 2 F x₀) (v : V) (w : W) (x y : X) :
    fderiv ℝ (fderiv ℝ fun z ↦ ⟪F z v, w⟫_ℝ) x₀ x y = ⟪fderiv ℝ (fderiv ℝ F) x₀ x y v, w⟫_ℝ := by
  simpa only [innerApplyL_apply] using
    (innerApplyL v w).fderiv_fderiv_comp_left_apply hF x y

/-- **The derivative of a family of operators is read off from its matrix elements.** -/
theorem fderiv_eq_of_inner (hF : DifferentiableAt ℝ F x₀)
    (h : ∀ v w, fderiv ℝ (fun z ↦ ⟪F z v, w⟫_ℝ) x₀ x = ⟪M v, w⟫_ℝ) : fderiv ℝ F x₀ x = M :=
  ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦
    (fderiv_inner_clm_apply hF v w x).symm.trans (h v w)

/-- **The second derivative of a family of operators is read off from its matrix elements.** -/
theorem fderiv_fderiv_eq_of_inner (hF : ContDiffAt ℝ 2 F x₀)
    (h : ∀ v w, fderiv ℝ (fderiv ℝ fun z ↦ ⟪F z v, w⟫_ℝ) x₀ x y = ⟪M v, w⟫_ℝ) :
    fderiv ℝ (fderiv ℝ F) x₀ x y = M :=
  ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦
    (fderiv_fderiv_inner_clm_apply hF v w x y).symm.trans (h v w)
