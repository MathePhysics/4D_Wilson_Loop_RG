module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Comparison of sums along an injection

`tsum_indicator_le_tsum_of_injective` and `tsum_indicator_le_tsum_indicator_of_subset`
belong beside `tsum_comp_le_tsum_of_injective` in
`Mathlib/Topology/Algebra/InfiniteSum/Order.lean`.
The bound for independent choices in [WL] `lem:group-weight`,
`ENNReal.tsum_prod_le_prod_sum`, is a candidate for
`Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean`.
-/

@[expose] public section

/-- An injection bounds the sum over the part of `I` mapping into `s` by the sum over `s`
whenever the summands are bounded there by their counterparts along the injection. -/
theorem tsum_indicator_le_tsum_of_injective {α β M : Type*} [AddCommMonoid M]
    [CompleteLattice M] [CanonicallyOrderedAdd M] [TopologicalSpace M] [SupConvergenceClass M]
    [IsOrderedAddMonoid M] [OrderClosedTopology M] {i : α → β} (hi : Function.Injective i)
    (I : Set α) (s : Set β) (f : α → M) (g : β → M)
    (h : ∀ a ∈ I, i a ∈ s → f a ≤ g (i a)) :
    ∑' a, (I ∩ i ⁻¹' s).indicator f a ≤ ∑' b, s.indicator g b := by
  refine le_trans (tsum_le_tsum ?_) (tsum_comp_le_tsum_of_injective hi (s.indicator g))
  refine Set.indicator_le' (fun a ha ↦ ?_) (fun _ _ ↦ zero_le)
  exact (h a ha.1 ha.2).trans_eq (Set.indicator_of_mem (show i a ∈ s from ha.2) g).symm

/-- In a canonically ordered monoid the sum over a smaller set is smaller. The version for real
series is `summable_and_tsum_indicator_le_of_subset`. -/
theorem tsum_indicator_le_tsum_indicator_of_subset {α M : Type*} [AddCommMonoid M]
    [CompleteLattice M] [CanonicallyOrderedAdd M] [TopologicalSpace M] [SupConvergenceClass M]
    [IsOrderedAddMonoid M] [OrderClosedTopology M] {s t : Set α} (h : s ⊆ t) (f : α → M) :
    ∑' a, s.indicator f a ≤ ∑' a, t.indicator f a :=
  tsum_le_tsum (Set.indicator_le_indicator_of_subset h fun _ ↦ zero_le)

open Finset
open scoped ENNReal

/-- Relax an injective encoding to independent finite choices at each index.
In [WL] `lem:group-weight` the indices are carrier and cluster pairs. -/
theorem ENNReal.tsum_prod_le_prod_sum {α β ι : Type*} (s : Finset ι) (t : ι → Finset β)
    (f : ι → β → ℝ≥0∞) (c : α → ι → β) (hc : ∀ a, ∀ i ∈ s, c a i ∈ t i)
    (hinj : ∀ a b, (∀ i ∈ s, c a i = c b i) → a = b) :
    ∑' a, ∏ i ∈ s, f i (c a i) ≤ ∏ i ∈ s, ∑ j ∈ t i, f i j := by
  classical
  let u : α → (i : s) → ↥(t i) := fun a i ↦ ⟨c a i, hc a _ i.2⟩
  have hu : Function.Injective u := by
    intro a b h
    exact hinj a b fun i hi ↦ congrArg Subtype.val (congrFun h ⟨i, hi⟩)
  have h := tsum_comp_le_tsum_of_injective hu
    (fun v ↦ ∏ i : s, f i (v i))
  rw [tsum_fintype (β := (i : s) → ↥(t i)),
    ← Fintype.prod_sum (fun (i : s) (j : t i) ↦ f i j)] at h
  simp_rw [← prod_coe_sort s]
  simpa only [sum_coe_sort] using h
