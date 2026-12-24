module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Group.Indicator

@[expose] public section

/-!
# Summability over a finite cover

`Summable.of_finite_cover`: a nonnegative real function which is summable on every set of a finite
cover of its domain is summable. The sets need not be disjoint (compare `summable_partition`).

A Mathlib candidate, for `Mathlib/Topology/Algebra/InfiniteSum/Real.lean`.
-/

open Finset

/-- **Summability over a finite cover**: a nonnegative real function which is summable on each set
`s i` of a finite family covering its domain is summable. -/
theorem Summable.of_finite_cover {α ι : Type*} [Finite ι] {f : α → ℝ} (hf : 0 ≤ f)
    {s : ι → Set α} (hs : ∀ a, ∃ i, a ∈ s i) (h : ∀ i, Summable fun a : s i => f a) :
    Summable f := by
  classical
  have := Fintype.ofFinite ι
  have hsum : Summable fun a => ∑ i, (s i).indicator f a :=
    summable_sum fun i _ => summable_subtype_iff_indicator.1 (h i)
  refine hsum.of_nonneg_of_le hf fun a => ?_
  obtain ⟨i, hi⟩ := hs a
  calc f a = (s i).indicator f a := (Set.indicator_of_mem hi _).symm
    _ ≤ ∑ j, (s j).indicator f a :=
      single_le_sum (fun j _ => Set.indicator_nonneg (fun a _ => hf a) a) (mem_univ i)
