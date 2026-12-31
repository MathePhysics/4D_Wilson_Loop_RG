module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The mean value inequality for a continuous seminorm

Mathlib's mean value inequality on a segment, `norm_image_sub_le_of_norm_deriv_le_segment'`, bounds
`‖f x - f a‖` by `C (x - a)` when `‖f'‖ ≤ C`.  The same holds for a continuous seminorm `p` in place
of the norm: by Hahn–Banach (`Seminorm.exists_clm_le_apply_eq`) a continuous linear functional
`ℓ ≤ p` attains `p (f x - f a)`, and the real function `ℓ ∘ f` has the derivative `ℓ ∘ f'`, with
`|ℓ ∘ f'| ≤ p ∘ f' ≤ C`.

## Main statements

* `Seminorm.apply_image_sub_le_of_apply_deriv_le_segment`: the mean value inequality on a segment
  for a continuous real seminorm.
* `DifferentiableAt.hasDerivAt_comp_ofReal`: the real derivative of the restriction of a complex
  differentiable map to the real line.
* `Seminorm.apply_comp_ofReal_sub_le_of_apply_deriv_le`: the mean value inequality along a real
  segment for a function of a complex variable, complex differentiable at the points of the
  segment, and a continuous complex seminorm.

## Implementation notes

`DifferentiableAt.hasDerivAt_comp_ofReal`, the first derivative of the restriction of a complex
differentiable map to the real line, belongs next to `ContDiffAt.iteratedDeriv_comp_ofReal` in
`ForMathlib/Analysis/Complex/RealDeriv.lean`, which too many modules import to be edited here.
The rest is a Mathlib candidate, for `Mathlib/Analysis/Calculus/MeanValue.lean`, next to
`norm_image_sub_le_of_norm_deriv_le_segment'` (with `Seminorm.exists_clm_le_apply_eq` moved to
`Mathlib/Analysis/LocallyConvex/WithSeminorms.lean`).

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `lem:carried-differences`: the
real derivatives of the two slices are integrated along the real segment in the seminorm of the
real paired readings.
-/

@[expose] public section

open Set

namespace Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The mean value inequality for a continuous seminorm**: if `p (f' x) ≤ C` on `[a, b)`, then
`p (f x - f a) ≤ C (x - a)` on `[a, b]`.  For the norm this is
`norm_image_sub_le_of_norm_deriv_le_segment'`. -/
theorem apply_image_sub_le_of_apply_deriv_le_segment (p : Seminorm ℝ E) (hp : Continuous p)
    {f f' : ℝ → E} {a b C : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (bound : ∀ x ∈ Ico a b, p (f' x) ≤ C) : ∀ x ∈ Icc a b, p (f x - f a) ≤ C * (x - a) := by
  intro x hx
  obtain ⟨ℓ, hℓ, hℓp⟩ := p.exists_clm_le_apply_eq hp (f x - f a)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := ℓ ∘ f) (f' := ℓ ∘ f')
    (fun y hy ↦ ℓ.hasFDerivAt.comp_hasDerivWithinAt y (hf y hy))
    (fun y hy ↦ (p.abs_le_of_le (f := ℓ.toLinearMap) hℓp _).trans (bound y hy)) x hx
  rw [← hℓ, map_sub]
  exact (le_abs_self _).trans h

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The restriction of a complex differentiable function to the real line has the complex
derivative as its real derivative (Mathlib's `HasDerivAt.comp_ofReal` for vector values). -/
theorem _root_.DifferentiableAt.hasDerivAt_comp_ofReal {h : ℂ → W} {x : ℝ}
    (hd : DifferentiableAt ℂ h x) :
    HasDerivAt (fun y : ℝ ↦ h y) (deriv h x) x := by
  have := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  simpa [Function.comp_def] using this

/-- **The mean value inequality along a real segment for a continuous complex seminorm**: if `h` is
complex differentiable at the real points of `[a, b]` and `U (h' x) ≤ C` there, then
`U (h x - h a) ≤ C (x - a)` on `[a, b]`. -/
theorem apply_comp_ofReal_sub_le_of_apply_deriv_le (U : Seminorm ℂ W) (hU : Continuous U)
    {h : ℂ → W} {a b C : ℝ} (hd : ∀ x ∈ Icc a b, DifferentiableAt ℂ h (x : ℂ))
    (bound : ∀ x ∈ Icc a b, U (deriv h x) ≤ C) {x : ℝ} (hx : x ∈ Icc a b) :
    U (h x - h a) ≤ C * (x - a) :=
  (U.restrictScalars ℝ).apply_image_sub_le_of_apply_deriv_le_segment hU
    (f := fun y : ℝ ↦ h y) (fun y hy ↦ (hd y hy).hasDerivAt_comp_ofReal.hasDerivWithinAt)
    (fun y hy ↦ bound y (Ico_subset_Icc_self hy)) x hx

end Seminorm
