module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Arrays with every entry in `s` and some entry in `t`: a union bound

For a finite product of copies of a σ-finite measure `μ`, the arrays all of whose entries lie in
`s` and one of whose entries lies in `t` have measure at most `#ι μ(t) μ(s) ^ (#ι - 1)`: they lie in
the union over the marked entry `i` of the rectangles with `t` at `i` and `s` elsewhere.

## Main statements

* `Set.setOf_forall_mem_and_exists_mem_subset_iUnion_pi`: the covering by rectangles.
* `MeasureTheory.Measure.pi_setOf_forall_mem_and_exists_mem_le`: the bound in `ℝ≥0∞`.
* `MeasureTheory.Measure.real_pi_setOf_forall_mem_and_exists_mem_le`: the bound in `ℝ`, for sets
  of finite measure.

## Implementation notes

The sets need not be measurable, nor `t ⊆ s`; for an empty index type both sides vanish.  The
natural home in Mathlib is `Mathlib/MeasureTheory/Constructions/Pi.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), the proof of `eq:excess-tests`: the sum over the position
  of the marked coordinate, the other coordinates integrated over bounded sets.
-/

@[expose] public section

open Finset

open scoped ENNReal

/-- The arrays with every entry in `s` and the entry `i` in `t` lie in the rectangle with `t` at `i`
and `s` elsewhere. -/
theorem Set.setOf_forall_mem_and_exists_mem_subset_iUnion_pi {ι α : Type*} [DecidableEq ι]
    (s t : Set α) :
    {x : ι → α | (∀ i, x i ∈ s) ∧ ∃ i, x i ∈ t} ⊆
      ⋃ i, Set.univ.pi (Function.update (fun _ ↦ s) i t) := by
  rintro x ⟨hs, i, ht⟩
  refine Set.mem_iUnion.2 ⟨i, Set.mem_univ_pi.2 fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using ht
  · simpa [Function.update_of_ne hj] using hs j

namespace MeasureTheory.Measure

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
  {s t : Set α}

/-- The rectangle with `t` at `i` and `s` elsewhere has measure `μ(t) μ(s) ^ (#ι - 1)`. -/
theorem pi_univ_pi_update [DecidableEq ι] (i : ι) (s t : Set α) :
    (Measure.pi fun _ : ι ↦ μ) (Set.univ.pi (Function.update (fun _ ↦ s) i t)) =
      μ t * μ s ^ (Fintype.card ι - 1) := by
  rw [pi_pi, ← mul_prod_erase univ _ (mem_univ i), Function.update_self,
    prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)], prod_const,
    card_erase_of_mem (mem_univ i), card_univ]

/-- **The arrays with every entry in `s` and some entry in `t`** have measure at most
`#ι μ(t) μ(s) ^ (#ι - 1)` (a union bound over the marked entry). -/
theorem pi_setOf_forall_mem_and_exists_mem_le (s t : Set α) :
    (Measure.pi fun _ : ι ↦ μ) {x | (∀ i, x i ∈ s) ∧ ∃ i, x i ∈ t} ≤
      Fintype.card ι * μ t * μ s ^ (Fintype.card ι - 1) := by
  classical
  refine (measure_mono (Set.setOf_forall_mem_and_exists_mem_subset_iUnion_pi s t)).trans
    ((measure_iUnion_fintype_le _ _).trans_eq ?_)
  simp only [pi_univ_pi_update, sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- **The arrays with every entry in `s` and some entry in `t`**, for sets of finite measure:
measure at most `#ι μ(t) μ(s) ^ (#ι - 1)`. -/
theorem real_pi_setOf_forall_mem_and_exists_mem_le (hs : μ s ≠ ∞) (ht : μ t ≠ ∞) :
    (Measure.pi fun _ : ι ↦ μ).real {x | (∀ i, x i ∈ s) ∧ ∃ i, x i ∈ t} ≤
      Fintype.card ι * μ.real t * μ.real s ^ (Fintype.card ι - 1) := by
  have h := ENNReal.toReal_mono (by finiteness) (pi_setOf_forall_mem_and_exists_mem_le μ s t)
  simpa [measureReal_def] using h

end MeasureTheory.Measure
