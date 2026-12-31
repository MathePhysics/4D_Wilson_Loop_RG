module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The mean value inequality along a segment

Mathlib's `Convex.norm_image_sub_le_of_norm_fderiv_le` bounds `f y - f x` by the norm of the
derivative of `f`.  Here only the derivative in the direction `y - x` enters, so that the bounds of
the partial derivatives of a function on a product space can be used separately.

## Main statements

* `norm_image_sub_le_of_norm_fderiv_apply_le`: if `‖D f(w)(y - x)‖ ≤ C` for `w` in the segment
  `[x, y]`, then `‖f y - f x‖ ≤ C`.
-/

public section

open Set AffineMap

/-- **The mean value inequality along a segment**: if `‖D f(w)(y - x)‖ ≤ C` at the points `w` of
the segment from `x` to `y`, then `‖f y - f x‖ ≤ C`. -/
theorem norm_image_sub_le_of_norm_fderiv_apply_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x y : E} {C : ℝ}
    (hf : ∀ w ∈ segment ℝ x y, DifferentiableAt 𝕜 f w)
    (hC : ∀ w ∈ segment ℝ x y, ‖fderiv 𝕜 f w (y - x)‖ ≤ C) : ‖f y - f x‖ ≤ C := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : lineMap x y t ∈ segment ℝ x y :=
    segment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem _ ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ ↦ f (lineMap x y t)) (f' := fun t ↦ fderiv 𝕜 f (lineMap x y t) (y - x))
    (fun t ht ↦ (((hf _ (hmem ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      (hasDerivAt_lineMap (a := x) (b := y))).hasDerivWithinAt)
    fun t ht ↦ hC _ (hmem (Ico_subset_Icc_self ht))
  simpa using h
