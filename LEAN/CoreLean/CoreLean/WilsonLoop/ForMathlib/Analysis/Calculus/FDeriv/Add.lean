module

public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The derivative of a map which commutes with a translation

If a map `f : E → F` sends the translates by `v` to translates by `w`, `f (x + v) = f x + w` for
every `x`, then its derivative is invariant under the translation by `v`:
`D f (x + v) = D f x`. No differentiability is needed, since `f` is differentiable at `x + v` iff
it is at `x` (and both derivatives are the junk value `0` together otherwise).

This is the form in which the Jacobian of a change of variables which acts as the identity on some
of the coordinates is a function of the other coordinates only (`v` ranging over the vectors
supported on the fixed coordinates, `w = v`).

A Mathlib candidate, for `Mathlib/Analysis/Calculus/FDeriv/Add.lean`, next to
`fderiv_comp_add_right` and `fderiv_add_const`.

## Main statements

* `hasFDerivAt_add_iff_of_forall_add`, `differentiableAt_add_iff_of_forall_add`: `f` has a
  derivative `f'` at `x + v` iff it has it at `x`.
* `fderiv_add_eq_of_forall_add`: `D f (x + v) = D f x`.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F}
  {v : E} {w : F}

/-- If `f (x + v) = f x + w` for every `x`, then `f` has the derivative `f'` at `x + v` iff it has
it at `x`. -/
theorem hasFDerivAt_add_iff_of_forall_add (h : ∀ x, f (x + v) = f x + w) (x : E) :
    HasFDerivAt f f' (x + v) ↔ HasFDerivAt f f' x := by
  rw [← hasFDerivAt_comp_add_right, show (fun y ↦ f (y + v)) = (f · + w) from funext h,
    hasFDerivAt_add_const_iff]

/-- If `f (x + v) = f x + w` for every `x`, then `f` is differentiable at `x + v` iff it is at
`x`. -/
theorem differentiableAt_add_iff_of_forall_add (h : ∀ x, f (x + v) = f x + w) (x : E) :
    DifferentiableAt 𝕜 f (x + v) ↔ DifferentiableAt 𝕜 f x := by
  rw [← differentiableAt_comp_add_right, show (fun y ↦ f (y + v)) = (f · + w) from funext h,
    differentiableAt_add_const_iff]

/-- **The derivative of a map which commutes with a translation is invariant under it**: if
`f (x + v) = f x + w` for every `x`, then `D f (x + v) = D f x`. -/
theorem fderiv_add_eq_of_forall_add (h : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv 𝕜 f (x + v) = fderiv 𝕜 f x := by
  rw [← fderiv_comp_add_right, show (fun y ↦ f (y + v)) = (f · + w) from funext h,
    fderiv_add_const]
