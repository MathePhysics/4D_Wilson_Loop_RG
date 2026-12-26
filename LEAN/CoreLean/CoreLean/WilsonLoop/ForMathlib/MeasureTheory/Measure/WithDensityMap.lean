module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The image of a measure with a density which factors through the map

For a measurable map `g` and a measurable density `f` on its target, the image under `g` of the
measure `μ` with the density `f ∘ g` is the image of `μ` with the density `f`.

## Main statements

* `MeasureTheory.Measure.map_withDensity_comp`: `(μ.withDensity (f ∘ g)).map g =
  (μ.map g).withDensity f`; `MeasureTheory.Measure.map_withDensity_comp₀` for an almost everywhere
  measurable map and density.
* `MeasureTheory.withDensity_mul₀'`: `μ.withDensity (f * g) = (μ.withDensity f).withDensity g`,
  for `g` almost everywhere measurable for `μ.withDensity f` only.
-/

@[expose] public section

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

/-- **The image of a measure with a density which factors through the map**, for an almost
everywhere measurable map and density: `(μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f`. -/
theorem map_withDensity_comp₀ (μ : Measure α) {g : α → β} (hg : AEMeasurable g μ) {f : β → ℝ≥0∞}
    (hf : AEMeasurable f (μ.map g)) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  obtain ⟨f', hf', hff'⟩ := hf
  have h₁ : f ∘ g =ᵐ[μ] f' ∘ hg.mk g :=
    (ae_of_ae_map hg hff').mp (hg.ae_eq_mk.mono fun x hx h ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← hx]; exact h)
  rw [withDensity_congr_ae hff', withDensity_congr_ae h₁, map_congr hg.ae_eq_mk,
    map_congr ((withDensity_absolutelyContinuous μ _).ae_le hg.ae_eq_mk),
    map_withDensity_comp μ hg.measurable_mk hf']

end MeasureTheory.Measure

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- **A density of a measure with a density**: `μ.withDensity (f * g) =
(μ.withDensity f).withDensity g`, for `g` almost everywhere measurable for `μ.withDensity f`;
`withDensity_mul₀` asks it for `μ`. -/
theorem withDensity_mul₀' {μ : Measure α} {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g (μ.withDensity f)) :
    μ.withDensity (f * g) = (μ.withDensity f).withDensity g := by
  ext A hA
  rw [withDensity_apply _ hA, withDensity_apply _ hA, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul₀' hf.restrict
      (by rw [← restrict_withDensity hA]; exact hg.restrict)]

end MeasureTheory
