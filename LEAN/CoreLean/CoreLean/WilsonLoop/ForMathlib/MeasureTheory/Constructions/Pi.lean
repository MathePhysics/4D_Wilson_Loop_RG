module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A finite product of measures which are not zero is not zero

## Main statements

* `MeasureTheory.Measure.pi.neZero`: the instance that `Measure.pi μ` is not zero when no `μ i`
  is.

A Mathlib candidate, for `Mathlib/MeasureTheory/Constructions/Pi.lean`.
-/

@[expose] public section

namespace MeasureTheory

namespace Measure

/-- A finite product of measures which are not zero is not zero. -/
instance pi.neZero {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] [∀ i, NeZero (μ i)] :
    NeZero (Measure.pi μ) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, μ i = 0 := by
    simpa [Measure.pi_univ, Finset.prod_eq_zero_iff] using congrArg (· Set.univ) h
  exact NeZero.ne (μ i) hi

end Measure

end MeasureTheory
