module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The measure of a constant rectangle in an iterated finite product

## Main statements

* `Set.setOf_forall_mem_eq_pi_pi` writes a common constraint on the entries of an array
  as an iterated product of sets.
* `MeasureTheory.Measure.pi_pi_setOf_forall_mem` computes its measure when all entries
  have the same σ-finite measure.

## Implementation notes

Apply `MeasureTheory.Measure.pi_pi` twice. The formula holds for arbitrary sets and
also when either index type is empty.
-/

@[expose] public section

variable {ι κ α : Type*}

/-- The arrays with every entry in `s` form the iterated product of copies of `s`. -/
theorem Set.setOf_forall_mem_eq_pi_pi (s : Set α) :
    {f : ι → κ → α | ∀ i x, f i x ∈ s} =
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ s := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]

namespace MeasureTheory.Measure

/-- For an array of independent coordinates with common measure `μ`, the measure of
the event that all entries belong to `s` is `μ s` raised to the number of entries. -/
theorem pi_pi_setOf_forall_mem [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (s : Set α) :
    (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ μ) {f | ∀ i x, f i x ∈ s} =
      μ s ^ (Fintype.card ι * Fintype.card κ) := by
  rw [Set.setOf_forall_mem_eq_pi_pi, Nat.mul_comm]
  simp only [pi_pi, Finset.prod_const, Finset.card_univ, pow_mul]

end MeasureTheory.Measure
