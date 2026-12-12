import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The derivatives of two functions intertwined near a point

If `g ∘ e = e' ∘ f` near a point `x`, for continuous linear equivalences `e`, `e'`, then
`Dg(e x)(e X) = e' (Df(x) X)`, with no differentiability of `f` or `g`: both sides are the junk
value `0` together (`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`).  It is the
covariance of the derivatives of maps which are intertwined by linear maps only on germs, such as
the linear part `Q̃` of the averages of the Core under the symmetries of the lattice.

`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq` is the case `g = f`, `e x = x`; it
belongs here as a corollary when `ForMathlib/Analysis/Calculus/FDeriv/Equiv.lean` is next edited
(it is kept apart here to spare the modules downstream of that file a rebuild).  A Mathlib
candidate, for `Mathlib/Analysis/Calculus/FDeriv/Equiv.lean`.
-/

open scoped Topology

namespace ContinuousLinearEquiv

variable {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- **The derivatives of two functions intertwined near a point**: if `g ∘ e = e' ∘ f` near `x`,
then `Dg(e x)(e X) = e' (Df(x) X)`.  No differentiability is needed. -/
theorem fderiv_apply_of_comp_eventuallyEq_comp (e : E ≃L[𝕜] E') (e' : F ≃L[𝕜] F') {f : E → F}
    {g : E' → F'} {x : E} (hfg : g ∘ e =ᶠ[𝓝 x] e' ∘ f) (X : E) :
    fderiv 𝕜 g (e x) (e X) = e' (fderiv 𝕜 f x X) := by
  have h := hfg.fderiv_eq (𝕜 := 𝕜)
  rw [e.comp_right_fderiv, e'.comp_fderiv] at h
  exact congrArg (· X) h

end ContinuousLinearEquiv
