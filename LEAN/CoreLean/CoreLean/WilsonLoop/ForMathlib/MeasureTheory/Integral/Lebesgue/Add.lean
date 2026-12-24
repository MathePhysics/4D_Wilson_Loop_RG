module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

/-!
# The lower integral of a finite sum

The sum of the lower integrals of finitely many functions is at most the lower integral of the
sum, with no measurability: the finite form of Mathlib's `le_lintegral_add`.  Mathlib's
`lintegral_finsetSum'` is the equality for a.e.-measurable functions.

## Main statements

* `MeasureTheory.le_lintegral_finsetSum`.
-/

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The sum of the lower integrals is at most the lower integral of the sum**, for finitely many
functions with no measurability (`le_lintegral_add`). -/
theorem le_lintegral_finsetSum {ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

end MeasureTheory
