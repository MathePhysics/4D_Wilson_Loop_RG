module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiExistsMem
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# A lower integral supported where at least one coordinate lies in a set

## Main statement

* `MeasureTheory.MeasurePreserving.lintegral_le_of_exists_mem_pi` bounds the lower integral
  of a weight at most one on a space carrying a finite array with product law. If some
  entry lies in `s` whenever the weight is nonzero, the bound is the number of entries
  times the probability of `s` under the common marginal law.

## Implementation notes

Use `Measure.pi_setOf_forall_mem_and_exists_mem_le` with no restriction on the unmarked
coordinates. Pull the event back along the array map using the inequality for preimages
of arbitrary sets. This allows the weight to depend on more than the array and avoids
measurability assumptions on the event or the weight.

## References

* Supplement, the proof of `eq:excess-tests`, summing over the possible positions
  of the maximum after translating the nontree bonds.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- A weight at most one supported where some coordinate of a map with product law lies
in `s` has lower integral at most `#ι μ(s)` (Supplement, the proof of `eq:excess-tests`).
Neither the weight nor the set needs to be measurable. -/
theorem MeasureTheory.MeasurePreserving.lintegral_le_of_exists_mem_pi
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {ν : Measure Ω} {μ : Measure α}
    [IsProbabilityMeasure μ] {f : Ω → ι → α}
    (hf : MeasurePreserving f ν (Measure.pi fun _ ↦ μ)) (s : Set α) (w : Ω → ℝ≥0∞)
    (hw : ∀ z, w z ≠ 0 → w z ≤ 1 ∧ ∃ i, f z i ∈ s) :
    ∫⁻ z, w z ∂ν ≤ Fintype.card ι * μ s := by
  let A : Set (ι → α) := {x | ∃ i, x i ∈ s}
  have hA : (Measure.pi fun _ : ι ↦ μ) A ≤ Fintype.card ι * μ s := by
    simpa [A] using Measure.pi_setOf_forall_mem_and_exists_mem_le (ι := ι) μ Set.univ s
  refine (lintegral_le_meas (s := f ⁻¹' A) ?_ ?_).trans ((hf.measure_preimage_le A).trans hA)
  · intro z
    by_cases hz : w z = 0
    · simp [hz]
    exact (hw z hz).1
  · intro z hz
    by_contra hne
    exact hz (hw z hne).2
