module

public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Finite sums over a subset bounded by the sum over the subset

`Summable.sum_le_tsum_subtype`: a finite sum over a part of a set `s`, of a function which is
nonnegative on `s`, is at most the sum over `s`.

A Mathlib candidate, for `Mathlib/Topology/Algebra/InfiniteSum/Order.lean`.
-/

@[expose] public section

variable {ι M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
  [TopologicalSpace M] [OrderClosedTopology M]

/-- A finite sum over a part `t` of a set `s`, of a function which is nonnegative on `s` and
summable over `s`, is at most the sum over `s`. -/
theorem Summable.sum_le_tsum_subtype {f : ι → M} {s : Set ι} (hf : Summable fun i : s => f i)
    (t : Finset ι) (ht : ∀ i ∈ t, i ∈ s) (h0 : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ t, f i ≤ ∑' i : s, f i := by
  classical
  rw [← Finset.sum_subtype_of_mem f ht]
  exact hf.sum_le_tsum _ fun i _ => h0 i i.2
