module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-!
# Uniform averages of finitely many measures

Two ways to make probability measures out of measures:

* the normalisation `(μ univ)⁻¹ • μ`, which is Mathlib's: a probability measure or zero for every
  measure (`isZeroOrProbabilityMeasureSMul`), and a probability measure for a finite nonzero
  measure (`isProbabilityMeasureSMul`);
* the uniform average `(card ι)⁻¹ • ∑ i, μ i` of a finite family of measures, whose value at a set
  is at most (equal to) `c` if every member's is (`Measure.inv_card_smul_sum_apply_le`,
  `Measure.inv_card_smul_sum_apply_eq`); in particular it is a probability measure if every
  member is.

## Implementation notes

Mathlib candidates, for `Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean`.  In the
project they give the measures `ν^r_X` and `ν_X` of the Core (`def:box-weight`(ii), (iii)), the
normalised weight of the box and its average over the `384` isometries `r`.
-/

open Set Finset

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {_ : MeasurableSpace α}

namespace Measure

variable {ι : Type*} [Fintype ι] (μ : ι → Measure α)

theorem inv_card_smul_sum_apply (s : Set α) :
    ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, μ i) s = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, μ i s := by
  rw [_root_.smul_apply, _root_.sum_apply, smul_eq_mul]

/-- **The uniform average of finitely many measures is at most `c` at a set** where each of them
is. -/
theorem inv_card_smul_sum_apply_le {s : Set α} {c : ℝ≥0∞} (h : ∀ i, μ i s ≤ c) :
    ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, μ i) s ≤ c := by
  rw [inv_card_smul_sum_apply]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  calc (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, μ i s ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ _i : ι, c := by
        gcongr with i
        exact h i
    _ = c := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **The uniform average of a nonempty finite family of measures is `c` at a set** where each of
them is. -/
theorem inv_card_smul_sum_apply_eq [Nonempty ι] {s : Set α} {c : ℝ≥0∞} (h : ∀ i, μ i s = c) :
    ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, μ i) s = c := by
  rw [inv_card_smul_sum_apply, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
    one_mul]

/-- **The uniform average of a nonempty finite family of probability measures is a probability
measure.** -/
instance [Nonempty ι] [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, μ i) :=
  ⟨inv_card_smul_sum_apply_eq μ fun _ ↦ measure_univ⟩

end Measure

end MeasureTheory
