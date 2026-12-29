module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# σ-finiteness of a factor of a product measure

## Main statements

* `MeasureTheory.Measure.sigmaFinite_right_of_prod`: if `μ.prod ν` is σ-finite and `μ` is an
  s-finite measure which is not zero, then `ν` is σ-finite.

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Prod.lean`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

namespace Measure

/-- **The right factor of a σ-finite product measure is σ-finite**, if the left factor is an
s-finite measure which is not zero. -/
theorem sigmaFinite_right_of_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [NeZero μ] [SFinite ν]
    [SigmaFinite (μ.prod ν)] : SigmaFinite ν := by
  -- For every set `S i` of finite measure of a spanning sequence of the product, the measures
  -- `g i b` of its sections are integrable, so that the points at which they reach `1 / (m + 1)`
  -- have finite measure; every point lies in such a set since the sections at it cover `α`,
  -- which is not null.
  let S := (μ.prod ν).toFiniteSpanningSetsIn
  let g (i : ℕ) (b : β) : ℝ≥0∞ := μ ((fun a ↦ (a, b)) ⁻¹' S.set i)
  have hg (i : ℕ) : Measurable (g i) := measurable_measure_prodMk_right (S.set_mem i)
  let T (p : ℕ × ℕ) : Set β := {b | ((p.2 : ℝ≥0∞) + 1)⁻¹ ≤ g p.1 b}
  refine Measure.sigmaFinite_of_countable (S := Set.range T) (Set.countable_range T) ?_ ?_
  · rintro _ ⟨⟨i, m⟩, rfl⟩
    refine (meas_ge_le_lintegral_div (hg i).aemeasurable (by simp) (by simp)).trans_lt ?_
    rw [← Measure.prod_apply_symm (S.set_mem i)]
    exact ENNReal.div_lt_top (S.finite i).ne (by simp)
  · refine Set.eq_univ_of_forall fun b ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i, g i b ≠ 0 := by
      by_contra! h
      have hU : ⋃ i, (fun a ↦ (a, b)) ⁻¹' S.set i = Set.univ := by
        rw [← Set.preimage_iUnion, S.spanning, Set.preimage_univ]
      exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 (hU ▸ measure_iUnion_null h))
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hi
    refine Set.mem_sUnion.2 ⟨T (i, m), ⟨_, rfl⟩, ?_⟩
    exact (ENNReal.inv_le_inv.2 le_self_add).trans hm.le

end Measure

end MeasureTheory
