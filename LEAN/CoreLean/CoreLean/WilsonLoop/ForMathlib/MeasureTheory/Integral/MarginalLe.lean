module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A bound on an integral against a product of probability measures from its marginals

For a product of probability measures, the integral of a measurable function is at most `c` if
its marginal over some finite set of coordinates (`MeasureTheory.lmarginal`, `∫⋯∫⁻_s, f ∂μ`) is
at most `c` at every point: integrating out the coordinates of `s` first and the others then, the
others carry total mass `1`.

## Main statements

* `MeasureTheory.lintegral_le_of_lmarginal_le_const`.

## Implementation notes

A Mathlib candidate, next to `lintegral_le_of_lmarginal_le` in
`Mathlib/MeasureTheory/Integral/Marginal.lean`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- **An integral against a product of probability measures is at most `c` if its marginal over a
finite set of coordinates is at most `c` everywhere.** -/
theorem lintegral_le_of_lmarginal_le_const {δ : Type*} {X : δ → Type*}
    [∀ i, MeasurableSpace (X i)] [Fintype δ] [DecidableEq δ] {μ : ∀ i, Measure (X i)}
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] (s : Finset δ) {f : (∀ i, X i) → ℝ≥0∞}
    (hf : Measurable f) {c : ℝ≥0∞} (h : ∀ x, (∫⋯∫⁻_s, f ∂μ) x ≤ c) : ∫⁻ x, f x ∂Measure.pi μ ≤ c :=
  calc ∫⁻ x, f x ∂Measure.pi μ ≤ ∫⁻ _, c ∂Measure.pi μ :=
        lintegral_le_of_lmarginal_le s hf measurable_const fun x ↦ (h x).trans_eq (by
          simp [lmarginal])
    _ = c := by simp

end MeasureTheory
