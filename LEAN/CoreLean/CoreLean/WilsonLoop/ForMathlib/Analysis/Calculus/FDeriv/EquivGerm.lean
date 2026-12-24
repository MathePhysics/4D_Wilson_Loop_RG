module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section

/-!
# The derivatives of two functions intertwined near a point

If `g ∘ e = e' ∘ f` near a point `x`, for continuous linear equivalences `e`, `e'`, then
`Dg(e x)(e X) = e' (Df(x) X)` and `D²g(e x)(e X, e Y) = e' (D²f(x)(X, Y))`, with no
differentiability of `f` or `g`: both sides are the junk value `0` together
(`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`,
`ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp`).  It is the covariance of
the derivatives of maps which are intertwined by linear maps only on germs, such as the linear
part `Q̃` and the part `C̃^{(2)}` of the second order of the averages of the Core under the
symmetries of the lattice.

The second derivative is the iterate `fderiv 𝕜 (fderiv 𝕜 g)`.  Both statements follow from the
conjugated case (`ContinuousLinearEquiv.fderiv_comp_comp_symm_apply`,
`ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply`): near `e x`, `g = e' ∘ f ∘ e⁻¹`
(`ContinuousLinearEquiv.eventuallyEq_comp_comp_symm`).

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

/-- **Intertwined near a point, read at the image**: if `g ∘ e = e' ∘ f` near `x`, then
`g = e' ∘ f ∘ e⁻¹` near `e x`. -/
theorem eventuallyEq_comp_comp_symm (e : E ≃L[𝕜] E') (e' : F ≃L[𝕜] F') {f : E → F}
    {g : E' → F'} {x : E} (hfg : g ∘ e =ᶠ[𝓝 x] e' ∘ f) : g =ᶠ[𝓝 (e x)] e' ∘ f ∘ e.symm := by
  rw [← e.map_nhds_eq]
  exact Filter.eventually_map.2 (hfg.mono fun y hy ↦ by simpa using hy)

/-- **The derivatives of two functions intertwined near a point**: if `g ∘ e = e' ∘ f` near `x`,
then `Dg(e x)(e X) = e' (Df(x) X)`.  No differentiability is needed. -/
theorem fderiv_apply_of_comp_eventuallyEq_comp (e : E ≃L[𝕜] E') (e' : F ≃L[𝕜] F') {f : E → F}
    {g : E' → F'} {x : E} (hfg : g ∘ e =ᶠ[𝓝 x] e' ∘ f) (X : E) :
    fderiv 𝕜 g (e x) (e X) = e' (fderiv 𝕜 f x X) := by
  rw [(eventuallyEq_comp_comp_symm e e' hfg).fderiv_eq, fderiv_comp_comp_symm_apply,
    e.symm_apply_apply, e.symm_apply_apply]

/-- **The second derivatives of two functions intertwined near a point**: if `g ∘ e = e' ∘ f`
near `x`, then `D²g(e x)(e X, e Y) = e' (D²f(x)(X, Y))`, the second derivative being the iterate
`fderiv 𝕜 (fderiv 𝕜 ·)`.  No differentiability is needed. -/
theorem fderiv_fderiv_apply_of_comp_eventuallyEq_comp (e : E ≃L[𝕜] E') (e' : F ≃L[𝕜] F')
    {f : E → F} {g : E' → F'} {x : E} (hfg : g ∘ e =ᶠ[𝓝 x] e' ∘ f) (X Y : E) :
    fderiv 𝕜 (fderiv 𝕜 g) (e x) (e X) (e Y) = e' (fderiv 𝕜 (fderiv 𝕜 f) x X Y) := by
  rw [(eventuallyEq_comp_comp_symm e e' hfg).fderiv.fderiv_eq,
    fderiv_fderiv_comp_comp_symm_apply, e.symm_apply_apply, e.symm_apply_apply,
    e.symm_apply_apply]

end ContinuousLinearEquiv
