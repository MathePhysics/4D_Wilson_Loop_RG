import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Change of variables along a measure-preserving map

Mathlib's `MeasureTheory.MeasurePreserving.integral_comp` asks the map to be a measurable
embedding, and `MeasureTheory.MeasurePreserving.integral_comp'` asks it to be a measurable
equivalence.  Neither is needed when the integrand is almost everywhere strongly measurable for
the target measure.

In [WL] it is used in the proof of reflection positivity
(`lem:lattice-reflection-positivity`).

## Main results

* `MeasureTheory.MeasurePreserving.integral_comp_of_aestronglyMeasurable`

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`.
-/

namespace MeasureTheory

/-- **Change of variables** along a measure-preserving map, for an integrand which is almost
everywhere strongly measurable for the target measure.  No injectivity of the map is needed. -/
theorem MeasurePreserving.integral_comp_of_aestronglyMeasurable {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} (hφ : MeasurePreserving φ μ ν) {g : Y → E}
    (hg : AEStronglyMeasurable g ν) : ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq] at hg ⊢
  exact (integral_map hφ.aemeasurable hg).symm

end MeasureTheory
