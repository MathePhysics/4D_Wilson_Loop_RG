module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

/-!
# The line derivative along a line on which the function is affine

If `t ↦ f(x + tv)` agrees near `0` with the affine function `t ↦ f(x) + tB`, then `f` has the line
derivative `B` at `x` in the direction `v`, and if `f` is differentiable at `x`, then
`Df(x) v = B`.

## Main statements

* `hasLineDerivAt_of_eventuallyEq_add_smul`: the line derivative along an affine line.
* `DifferentiableAt.fderiv_apply_eq_of_eventuallyEq_add_smul`: `Df(x) v = B`.
-/

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x v : E} {B : F}

/-- **The line derivative along a line on which the function is affine**: if
`f(x + tv) = f(x) + tB` for `t` near `0`, then `f` has the line derivative `B` at `x` along `v`. -/
theorem hasLineDerivAt_of_eventuallyEq_add_smul
    (h : (fun t : 𝕜 ↦ f (x + t • v)) =ᶠ[𝓝 0] fun t ↦ f x + t • B) :
    HasLineDerivAt 𝕜 f B x v := by
  have h₁ : HasDerivAt (fun t : 𝕜 ↦ f x + t • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const B).const_add (f x)
  exact h₁.congr_of_eventuallyEq h

/-- **The derivative along a line on which the function is affine**: if `f` is differentiable at
`x` and `f(x + tv) = f(x) + tB` for `t` near `0`, then `Df(x) v = B`. -/
theorem DifferentiableAt.fderiv_apply_eq_of_eventuallyEq_add_smul (hf : DifferentiableAt 𝕜 f x)
    (h : (fun t : 𝕜 ↦ f (x + t • v)) =ᶠ[𝓝 0] fun t ↦ f x + t • B) :
    fderiv 𝕜 f x v = B :=
  (hf.hasFDerivAt.hasLineDerivAt v).unique (hasLineDerivAt_of_eventuallyEq_add_smul h)
