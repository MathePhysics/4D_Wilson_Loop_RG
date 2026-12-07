import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The derivatives of a function conjugated by continuous linear equivalences

For `f : E → F` and continuous linear equivalences `e : E ≃L[𝕜] E'`, `e' : F ≃L[𝕜] F'`, the
first and second derivatives of `e' ∘ f ∘ e.symm` are those of `f`, their arguments read through
`e.symm` and their values through `e'`; no differentiability of `f` is needed (both sides are the
junk value `0` together).  This is the covariance of the linear part and of the part of the second
order of a covariant map, such as `Q̃` and `C̃^{(2)}` of the Core under the gauge
transformations.

Mathlib has the composition on one side for the iterated derivatives
(`ContinuousLinearEquiv.iteratedFDeriv_comp_left`, `ContinuousLinearMap.iteratedFDeriv_comp_right`,
`ContinuousLinearMap.iteratedFDerivWithin_comp_right`), stated in terms of `iteratedFDeriv`; the
statements here are about `fderiv` and its iterate `fderiv (fderiv f)` directly.  A Mathlib
candidate, for `Mathlib/Analysis/Calculus/FDeriv/Equiv.lean`.
-/

namespace ContinuousLinearEquiv

variable {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- **The derivative of a conjugated function**: `D(e' ∘ f ∘ e⁻¹)(x) = e' ∘ Df(e⁻¹ x) ∘ e⁻¹`. -/
theorem fderiv_comp_comp_symm (e : E ≃L[𝕜] E') (e' : F ≃L[𝕜] F') (f : E → F) :
    fderiv 𝕜 (e' ∘ f ∘ e.symm) = e.arrowCongr e' ∘ fderiv 𝕜 f ∘ e.symm := by
  funext x
  rw [Function.comp_apply, Function.comp_apply, e'.comp_fderiv, e.symm.comp_right_fderiv]
  rfl

/-- `D(e' ∘ f ∘ e⁻¹)(x) X = e' (Df(e⁻¹ x)(e⁻¹ X))`. -/
theorem fderiv_comp_comp_symm_apply (e : E ≃L[𝕜] E') (e' : F ≃L[𝕜] F') (f : E → F) (x X : E') :
    fderiv 𝕜 (e' ∘ f ∘ e.symm) x X = e' (fderiv 𝕜 f (e.symm x) (e.symm X)) := by
  rw [fderiv_comp_comp_symm]
  rfl

/-- **The second derivative of a conjugated function**:
`D²(e' ∘ f ∘ e⁻¹)(x)(X, Y) = e' (D²f(e⁻¹ x)(e⁻¹ X, e⁻¹ Y))`. -/
theorem fderiv_fderiv_comp_comp_symm_apply (e : E ≃L[𝕜] E') (e' : F ≃L[𝕜] F') (f : E → F)
    (x X Y : E') :
    fderiv 𝕜 (fderiv 𝕜 (e' ∘ f ∘ e.symm)) x X Y =
      e' (fderiv 𝕜 (fderiv 𝕜 f) (e.symm x) (e.symm X) (e.symm Y)) := by
  rw [fderiv_comp_comp_symm, fderiv_comp_comp_symm]
  rfl

end ContinuousLinearEquiv
