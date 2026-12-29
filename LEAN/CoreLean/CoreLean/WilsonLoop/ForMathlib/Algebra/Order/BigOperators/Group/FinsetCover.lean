module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sums over a finite set which is covered by finite sets

A sum of nonnegative terms over a finite set `s` is at most the sum over `k` of its sums over the
sets `u k`, if every element of `s` lies in one of the `u k`.  In the applications the elements of
`s` are finite sets, and `u k` consists of those which contain `k`.
-/

public section

namespace Finset

variable {ι κ M : Type*} [AddCommMonoid M] [PartialOrder M] [AddLeftMono M]

/-- **The union bound for finite sums**: if every element of `s` lies in one of the sets `u k`,
`k ∈ t`, on which `f` is nonnegative, then `∑ i ∈ s, f i ≤ ∑ k ∈ t, ∑ i ∈ u k, f i`.  For
infinite sums, as in `ℝ≥0∞`, it is `tsum_biUnion_le`. -/
theorem sum_le_sum_sum_of_forall_exists_mem {s : Finset ι} {t : Finset κ} {u : κ → Finset ι}
    {f : ι → M} (h : ∀ i ∈ s, ∃ k ∈ t, i ∈ u k) (hf : ∀ k ∈ t, ∀ i ∈ u k, 0 ≤ f i) :
    ∑ i ∈ s, f i ≤ ∑ k ∈ t, ∑ i ∈ u k, f i := by
  classical
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, ∑ k ∈ t with i ∈ u k, f i := by
        refine sum_le_sum fun i hi ↦ ?_
        obtain ⟨k, hk, hik⟩ := h i hi
        exact single_le_sum (f := fun _ ↦ f i) (fun k hk ↦ hf k (mem_filter.1 hk).1 i
          (mem_filter.1 hk).2) (mem_filter.2 ⟨hk, hik⟩)
    _ = ∑ k ∈ t, ∑ i ∈ s with i ∈ u k, f i := by
        simp only [sum_filter]
        exact sum_comm
    _ ≤ ∑ k ∈ t, ∑ i ∈ u k, f i := sum_le_sum fun k hk ↦
        sum_le_sum_of_subset_of_nonneg (fun i hi ↦ (mem_filter.1 hi).2) fun i hi _ ↦ hf k hk i hi

end Finset
