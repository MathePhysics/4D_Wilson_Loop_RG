module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.ApplyCongr

/-!
# Derivatives of functions invariant under a projection

## Main statement

* `fderiv_apply_of_projection` projects a direction without changing the derivative.

## Implementation notes

The two lines through the base point have the same projection. By
`fderiv_apply_congr_of_line`, neither differentiability nor continuity of the projection
is needed. The base point may lie outside the range of the projection.

## References

Supplement `eq:gradient-representation`, applied to the projection onto Lie-valued forms.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `f` reads only the projection of its argument, then its derivative reads only the
projection of the direction. -/
theorem fderiv_apply_of_projection {S : Submodule 𝕜 E} (P : E →ₗ[𝕜] S)
    (hP : ∀ y : S, P y = y) {f : E → F} (hf : ∀ y, f (P y) = f y) (x v : E) :
    fderiv 𝕜 f x (P v) = fderiv 𝕜 f x v := by
  refine fderiv_apply_congr_of_line fun t ↦ ?_
  rw [← hf (x + t • (P v).val), ← hf (x + t • v), map_add, map_add, map_smul, map_smul, hP]
