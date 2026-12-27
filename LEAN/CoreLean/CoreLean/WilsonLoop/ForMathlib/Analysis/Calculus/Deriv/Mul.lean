module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivatives of curves of units, and of products with a factor vanishing at the point

The forms for curves of `HasFDerivAt.val_units_inv` and
`ContinuousAt.hasFDerivAt_mul_of_eq_zero` (`ForMathlib/Analysis/Calculus/FDeriv/Mul.lean`).

* Along a curve `g` of units whose values have the derivative `g'` at `x`, the inverses have the
  derivative `-(g x)⁻¹ g' (g x)⁻¹` (`HasDerivAt.val_units_inv`).  This is the form in which curves
  of invertible matrices, such as `t ↦ e^{itX}`, occur.
* If `f x = 0`, `(g f)'(x) = g(x) f'(x)` for `g` only continuous at `x`
  (`ContinuousAt.hasDerivAt_mul_of_eq_zero`).

Mathlib candidates, for `Mathlib/Analysis/Calculus/Deriv/Mul.lean`.

## Main statements

* `HasDerivAt.val_units_inv`: the derivative of `t ↦ (g t)⁻¹`.
* `ContinuousAt.hasDerivAt_mul_of_eq_zero`: `(g f)'(x) = g(x) f'(x)` where `f(x) = 0`.
-/

@[expose] public section

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **The derivative of the inverses of a curve of units**: where `t ↦ (g t : A)` has the
derivative `g'`, `t ↦ ((g t)⁻¹ : A)` has the derivative `-(g x)⁻¹ g' (g x)⁻¹`. -/
theorem HasDerivAt.val_units_inv [HasSummableGeomSeries A] {g : 𝕜 → Aˣ} {g' : A} {x : 𝕜}
    (hg : HasDerivAt (fun t ↦ (g t : A)) g' x) :
    HasDerivAt (fun t ↦ (((g t)⁻¹ : Aˣ) : A)) (-(↑(g x)⁻¹ * g' * ↑(g x)⁻¹)) x := by
  simpa [mul_assoc] using hg.hasFDerivAt.val_units_inv.hasDerivAt

/-- **The derivative of a product whose second factor vanishes at the point**: if `f x = 0`, `f`
has the derivative `f'` at `x` and `g` is continuous at `x`, then `t ↦ g t * f t` has the
derivative `g x * f'` at `x` (`ContinuousAt.hasFDerivAt_mul_of_eq_zero`). -/
theorem ContinuousAt.hasDerivAt_mul_of_eq_zero {f g : 𝕜 → A} {f' : A} {x : 𝕜}
    (hg : ContinuousAt g x) (hf : HasDerivAt f f' x) (h0 : f x = 0) :
    HasDerivAt (fun t ↦ g t * f t) (g x * f') x := by
  simpa using (hg.hasFDerivAt_mul_of_eq_zero hf.hasFDerivAt h0).hasDerivAt
