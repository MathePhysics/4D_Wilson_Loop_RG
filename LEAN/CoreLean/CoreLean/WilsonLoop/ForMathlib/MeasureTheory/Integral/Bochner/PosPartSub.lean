module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# An integral is at most a comparison integral plus the positive part of the excess

For integrable real functions `f` and `g`, pointwise `f = g + (f - g) ≤ g + (f - g)⁺`, so
`∫ f ≤ ∫ g + ∫ (f - g)⁺`.  This splits an integral into an allowance `g`, estimated on its own, and
a nonnegative remainder `(f - g)⁺`, to which several separate estimates can be applied at once (the
proof of Supplement `eq:excess-tests`, with the allowance `D (1 - P_A)`).

## Main statements

* `MeasureTheory.integrable_posPart_sub`: `(f - g)⁺` is integrable.
* `MeasureTheory.integral_le_integral_add_integral_posPart_sub`: `∫ f ≤ ∫ g + ∫ (f - g)⁺`.

Mathlib candidate, for `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`.
-/

@[expose] public section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- The positive part of the difference of two integrable real functions is integrable. -/
theorem integrable_posPart_sub (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ (f x - g x)⁺) μ :=
  (hf.sub hg).pos_part

/-- **An integral is at most a comparison integral plus the positive part of the excess**:
`∫ f ≤ ∫ g + ∫ (f - g)⁺` for integrable real `f`, `g`. -/
theorem integral_le_integral_add_integral_posPart_sub (hf : Integrable f μ)
    (hg : Integrable g μ) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ + ∫ x, (f x - g x)⁺ ∂μ := by
  rw [← integral_add hg (integrable_posPart_sub hf hg)]
  exact integral_mono hf (hg.add (integrable_posPart_sub hf hg)) fun x ↦ by
    simpa only [← sup_eq_add_posPart_sub] using le_sup_left

end MeasureTheory
