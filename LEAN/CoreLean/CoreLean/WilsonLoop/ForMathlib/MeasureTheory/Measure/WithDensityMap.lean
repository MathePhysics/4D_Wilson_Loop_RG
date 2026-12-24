module

public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# The image of a measure with a density which factors through the map

For a measurable map `g` and a measurable density `f` on its target, the image under `g` of the
measure `μ` with the density `f ∘ g` is the image of `μ` with the density `f`.

## Main statements

* `MeasureTheory.Measure.map_withDensity_comp`: `(μ.withDensity (f ∘ g)).map g =
  (μ.map g).withDensity f`.
-/

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **The image of a measure with a density which factors through the map**:
`(μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f`. -/
theorem map_withDensity_comp (μ : Measure α) {g : α → β} (hg : Measurable g) {f : β → ℝ≥0∞}
    (hf : Measurable f) : (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hg, Function.comp_def]

end MeasureTheory.Measure
