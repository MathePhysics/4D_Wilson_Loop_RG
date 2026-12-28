module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Null sets of a product measure through the sections at the points of the second factor

Mathlib's `MeasureTheory.Measure.measure_prod_null` characterises the null measurable sets of
`μ.prod ν` by the sections `{y | (x, y) ∈ s}` at the points `x` of the first factor.  This file has
the companion statement for the sections `{x | (x, y) ∈ s}` at the points `y` of the second factor,
for s-finite measures (`Measure.prod_swap`).

## Main statements

* `MeasureTheory.Measure.measure_prod_null_right`: `(μ.prod ν) s = 0` iff for `ν`-almost every `y`
  the section of `s` at `y` is `μ`-null.
* `MeasureTheory.Measure.measure_prod_ne_zero_iff_right`: `(μ.prod ν) s ≠ 0` iff the points `y`
  whose section is not `μ`-null are not `ν`-null.

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Prod.lean`.
-/

@[expose] public section

namespace MeasureTheory

namespace Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν] {s : Set (α × β)}

/-- **A measurable set is null for a product measure iff almost all its sections at the points of
the second factor are null** (`measure_prod_null` for the swapped product). -/
theorem measure_prod_null_right (hs : MeasurableSet s) :
    μ.prod ν s = 0 ↔ (fun y ↦ μ ((·, y) ⁻¹' s)) =ᵐ[ν] 0 := by
  rw [← prod_swap, map_apply measurable_swap hs, measure_prod_null (hs.preimage measurable_swap)]
  rfl

/-- **A measurable set is not null for a product measure iff the points of the second factor at
which its section is not null form a set which is not null.** -/
theorem measure_prod_ne_zero_iff_right (hs : MeasurableSet s) :
    μ.prod ν s ≠ 0 ↔ ν {y | μ ((·, y) ⁻¹' s) ≠ 0} ≠ 0 := by
  rw [Ne, measure_prod_null_right hs, Filter.EventuallyEq, ae_iff]
  rfl

end Measure

end MeasureTheory
