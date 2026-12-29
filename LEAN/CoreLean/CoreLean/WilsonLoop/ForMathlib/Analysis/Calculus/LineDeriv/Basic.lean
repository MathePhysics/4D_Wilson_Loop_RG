module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Line derivatives: affine lines and Lipschitz bounds along a line

If `t ↦ f(x + tv)` agrees near `0` with the affine function `t ↦ f(x) + tB`, then `f` has the line
derivative `B` at `x` in the direction `v`, and if `f` is differentiable at `x`, then
`Df(x) v = B`.

Mathlib's converses of the mean value inequality (`HasLineDerivAt.le_of_lip'`,
`HasFDerivAt.le_of_lip'`) ask a Lipschitz bound on a whole neighbourhood of the point.  The
derivative in a direction `v` needs it only on the line through the point in the direction `v`: if
`‖f (x + t v) - f x‖ ≤ K ‖t‖` for the small `t`, the derivative of `f` at `x` in the direction `v`
has a norm of at most `K`.  This is the form in which a bound of the type
`‖f(x', y) - f(x, y) - (x' - x)‖ ≤ K ‖x' - x‖` of a function of two variables bounds its partial
derivatives.

## Main statements

* `hasLineDerivAt_of_eventuallyEq_add_smul`: the line derivative along an affine line.
* `DifferentiableAt.fderiv_apply_eq_of_eventuallyEq_add_smul`: `Df(x) v = B`.
* `HasLineDerivAt.norm_le_of_eventually_norm_sub_le`: `‖f'‖ ≤ K` for the derivative `f'` of `f` at
  `x` in the direction `v`, from `‖f (x + t v) - f x‖ ≤ K ‖t‖` near `t = 0`.
* `HasFDerivAt.norm_apply_le_of_eventually_norm_sub_le`: the same for `Df(x) v`.
-/

@[expose] public section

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

/-- **A Lipschitz bound along a line bounds the derivative in its direction**: if `f` has the
derivative `f'` at `x` in the direction `v` and `‖f (x + t v) - f x‖ ≤ K ‖t‖` for `t` near `0`,
with `K ≥ 0`, then `‖f'‖ ≤ K`. -/
theorem HasLineDerivAt.norm_le_of_eventually_norm_sub_le {E' : Type*} [AddCommGroup E']
    [Module 𝕜 E'] {f : E' → F} {f' : F} {x v : E'} (hf : HasLineDerivAt 𝕜 f f' x v) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ᶠ t in 𝓝 (0 : 𝕜), ‖f (x + t • v) - f x‖ ≤ K * ‖t‖) : ‖f'‖ ≤ K :=
  HasDerivAt.le_of_lip' hf hK (h.mono fun t ht ↦ by simpa using ht)

/-- **A Lipschitz bound along a line bounds the derivative in its direction**: if `f` has the
derivative `f'` at `x` and `‖f (x + t v) - f x‖ ≤ K ‖t‖` for `t` near `0`, with `K ≥ 0`, then
`‖f' v‖ ≤ K`. -/
theorem HasFDerivAt.norm_apply_le_of_eventually_norm_sub_le {f' : E →L[𝕜] F}
    (hf : HasFDerivAt f f' x) (v : E) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ t in 𝓝 (0 : 𝕜), ‖f (x + t • v) - f x‖ ≤ K * ‖t‖) : ‖f' v‖ ≤ K :=
  (hf.hasLineDerivAt v).norm_le_of_eventually_norm_sub_le hK h
