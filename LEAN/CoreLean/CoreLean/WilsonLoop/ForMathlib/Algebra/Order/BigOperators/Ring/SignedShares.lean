module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Signed shares of a sum of nonnegative bounds

`Finset.exists_eq_sum_of_abs_le_sum` distributes a signed total among finitely many
indices in proportion to their bounds.
-/

public section

namespace Finset

/-- Allocate a signed total in proportion to nonnegative bounds, taking all shares
zero if the bounds sum to zero. -/
theorem exists_eq_sum_of_abs_le_sum {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {r : ι → 𝕜} (hr : ∀ i, 0 ≤ r i) {z : 𝕜}
    (hz : |z| ≤ ∑ i, r i) :
    ∃ u : ι → 𝕜, z = ∑ i, u i ∧ ∀ i, |u i| ≤ r i := by
  have hr₀ : 0 ≤ ∑ i, r i := sum_nonneg fun i _ ↦ hr i
  rcases hr₀.eq_or_lt with h | h
  · have hz₀ : z = 0 := abs_eq_zero.mp ((hz.trans_eq h.symm).antisymm (abs_nonneg _))
    refine ⟨fun _ ↦ 0, by simp [hz₀], fun i ↦ ?_⟩
    simpa only [abs_zero] using hr i
  have hscale : |z / ∑ i, r i| ≤ 1 := by
    rw [abs_div, abs_of_pos h]
    exact (div_le_one h).2 hz
  refine ⟨fun i ↦ (z / ∑ j, r j) * r i, ?_, fun i ↦ ?_⟩
  · rw [← mul_sum, div_mul_cancel₀ _ h.ne']
  · rw [abs_mul, abs_of_nonneg (hr i)]
    exact mul_le_of_le_one_left (hr i) hscale

end Finset
