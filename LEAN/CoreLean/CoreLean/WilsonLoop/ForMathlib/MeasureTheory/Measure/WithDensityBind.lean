module

public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# The composition with a kernel which keeps a density

If a kernel `η` on `α` keeps the value of a measurable function `g`, almost surely at every point
(`∀ x, ∀ᵐ y ∂η x, g y = g x`), then composing with `η` commutes with taking the density `g`:
`η ∘ₘ (μ.withDensity g) = (η ∘ₘ μ).withDensity g`.  Both sides give a measurable set `s` the
mass `∫⁻ x, g x * η x s ∂μ`.  No finiteness of `μ` or `η` is needed.

## Main statements

* `MeasureTheory.Measure.comp_withDensity_of_ae_eq`:
  `η ∘ₘ (μ.withDensity g) = (η ∘ₘ μ).withDensity g` if `η` keeps `g` almost surely.
-/

@[expose] public section

open ProbabilityTheory

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- **The composition with a kernel which keeps a density commutes with the density**: if
`∀ x, ∀ᵐ y ∂η x, g y = g x` for a measurable `g`, then
`η ∘ₘ (μ.withDensity g) = (η ∘ₘ μ).withDensity g`, for every measure `μ` and every kernel `η`. -/
theorem comp_withDensity_of_ae_eq (μ : Measure α) (η : Kernel α α) {g : α → ℝ≥0∞}
    (hg : Measurable g) (h : ∀ x, ∀ᵐ y ∂η x, g y = g x) :
    η ∘ₘ (μ.withDensity g) = (η ∘ₘ μ).withDensity g := by
  ext s hs
  rw [bind_apply hs η.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hg
      (η.measurable_coe hs), withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_bind η.aemeasurable (hg.indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, ← lintegral_indicator_const hs, lintegral_congr_ae]
  filter_upwards [h x] with y hy
  by_cases hys : y ∈ s <;> simp [hys, hy]

end MeasureTheory.Measure
