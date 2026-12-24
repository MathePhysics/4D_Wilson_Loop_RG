module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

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

The derivative of a covariant map is covariant: if `f ∘ e = e' ∘ f` near a point `x` fixed by
`e`, then `Df(x) ∘ e = e' ∘ Df(x)` (`fderiv_apply_of_comp_eventuallyEq`), as for the derivatives at
`0` of the maps of the fields which commute with the constant gauge transformations.
-/

open scoped Topology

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

/-- **The derivative of a covariant map is covariant**: if `f ∘ e = e' ∘ f` near a point `x` with
`e x = x`, then `Df(x)(e X) = e' (Df(x) X)`.  No differentiability of `f` is needed (both sides
are `0` otherwise). -/
theorem fderiv_apply_of_comp_eventuallyEq (e : E ≃L[𝕜] E) (e' : F ≃L[𝕜] F) {f : E → F} {x : E}
    (hx : e x = x) (hf : f ∘ e =ᶠ[𝓝 x] e' ∘ f) (X : E) :
    fderiv 𝕜 f x (e X) = e' (fderiv 𝕜 f x X) := by
  have h := hf.fderiv_eq (𝕜 := 𝕜)
  rw [e.comp_right_fderiv, e'.comp_fderiv, hx] at h
  exact congrArg (· X) h

end ContinuousLinearEquiv
