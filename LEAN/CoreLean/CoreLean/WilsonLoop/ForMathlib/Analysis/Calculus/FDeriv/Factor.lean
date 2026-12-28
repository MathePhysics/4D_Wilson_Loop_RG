module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The derivatives of two functions which factor through each other

If `f = f' ∘ T` near `x` and `f' = f ∘ T'` near `T x`, with continuous linear maps `T`, `T'` such
that `T' (T x) = x`, then `Df(x) = Df'(T x) ∘ T`, whether or not the functions are differentiable:
if `f'` is differentiable at `T x` this is the chain rule, and otherwise neither is
(`f' = f ∘ T'` near `T x`), and both derivatives vanish.  This is how a function of the values of
its argument on a finite set (a local function on a lattice) has the same derivative on all the
spaces which hold that set: the two functions read the same data through the restriction maps `T`
and `T'`.

## Main statements

* `fderiv_eq_comp_of_eventuallyEq_comp`: `Df(x) = Df'(T x) ∘ T`.
* `fderiv_eq_comp_of_factors`: the case of global factorisations at `0`.
-/

@[expose] public section

open Filter
open scoped Topology

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivatives of two functions which factor through each other near a point**: if
`f = f' ∘ T` near `x` and `f' = f ∘ T'` near `T x`, with continuous linear maps `T`, `T'` such that
`T' (T x) = x`, then `Df(x) = Df'(T x) ∘ T`, also when `f'`, and so `f`, is not differentiable. -/
theorem fderiv_eq_comp_of_eventuallyEq_comp {f : E → F} {f' : E' → F} {x : E} (T : E →L[𝕜] E')
    (T' : E' →L[𝕜] E) (hx : T' (T x) = x) (h : f =ᶠ[𝓝 x] f' ∘ T)
    (h' : f' =ᶠ[𝓝 (T x)] f ∘ T') :
    fderiv 𝕜 f x = (fderiv 𝕜 f' (T x)).comp T := by
  by_cases hd : DifferentiableAt 𝕜 f' (T x)
  · rw [h.fderiv_eq, fderiv_comp x hd T.differentiableAt, T.fderiv]
  · have hd' : ¬ DifferentiableAt 𝕜 f x := fun hdf ↦ hd <|
      h'.differentiableAt_iff.2
        (DifferentiableAt.comp _ (by rwa [hx]) T'.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd,
      ContinuousLinearMap.zero_comp]

/-- **The derivatives at `0` of two functions which factor through each other**: if
`f = f' ∘ T` and `f' = f ∘ T'` with continuous linear maps `T`, `T'`, then `Df(0) = Df'(0) ∘ T`
(`fderiv_eq_comp_of_eventuallyEq_comp`). -/
theorem fderiv_eq_comp_of_factors {f : E → F} {f' : E' → F} (T : E →L[𝕜] E') (T' : E' →L[𝕜] E)
    (h : ∀ x, f x = f' (T x)) (h' : ∀ x', f' x' = f (T' x')) :
    fderiv 𝕜 f 0 = (fderiv 𝕜 f' 0).comp T := by
  simpa only [map_zero] using fderiv_eq_comp_of_eventuallyEq_comp (x := 0) T T'
    (by rw [map_zero, map_zero]) (.of_forall h) (.of_forall h')
