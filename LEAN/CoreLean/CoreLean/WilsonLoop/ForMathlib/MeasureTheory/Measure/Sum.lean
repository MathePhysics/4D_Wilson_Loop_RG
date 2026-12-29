module

public import Mathlib.MeasureTheory.Measure.Sum

/-!
# The sum of a family of measures indexed by a sigma type

## Main statements

* `MeasureTheory.Measure.sum_sigma`: the sum of a family of measures indexed by `Σ i, κ i` is the
  sum over `i` of the sums over `κ i`.
-/

@[expose] public section

namespace MeasureTheory.Measure

variable {α ι : Type*} {κ : ι → Type*} [MeasurableSpace α]

/-- **The sum of a family of measures indexed by a sigma type is the iterated sum**:
`sum μ = sum fun i ↦ sum fun j ↦ μ ⟨i, j⟩`.  `Measure.sum_sum` is its non-dependent case, over
`ι × ι'`. -/
theorem sum_sigma (μ : (Σ i, κ i) → Measure α) :
    sum μ = sum fun i ↦ sum fun j ↦ μ ⟨i, j⟩ := by
  ext s hs
  simp only [Measure.sum_apply _ hs, tsum_sigma']

end MeasureTheory.Measure
