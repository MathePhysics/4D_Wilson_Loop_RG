module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The union bound for series, and summability over a finite cover

For real functions, the sum of `f ≥ 0` over a set covered by finitely many sets `u i`, on each of
which `f` is at most a nonnegative `g i` with a convergent sum, converges and is at most the sum
of the sums of the `g i` over the `u i`.  In a canonically ordered monoid such as `ℝ≥0∞` this is
`tsum_biUnion_le`.  The sets need not be disjoint (compare `summable_partition`).

## Main statements

* `summable_and_tsum_indicator_le_sum`: the union bound with majorants.
* `summable_and_tsum_indicator_le_sum_indicator`: the case `g i = f`.
* `Summable.of_finite_cover`: a nonnegative real function which is summable on every set of a
  finite cover of its domain is summable (the qualitative part, for a cover of the whole domain).

Mathlib candidates, for `Mathlib/Topology/Algebra/InfiniteSum/Real.lean`.
-/

@[expose] public section

open Finset

variable {α ι : Type*} {f : α → ℝ} {g : ι → α → ℝ} {A : Set α} {u : ι → Set α} {s : Finset ι}

/-- **The union bound for series, with majorants**: if `f ≥ 0` on `A`, every point `a` of `A`
lies in a set `u i`, `i ∈ s`, with `f a ≤ g i a`, and each `g i` is nonnegative on `u i` with a
convergent sum over `u i`, then the sum of `f` over `A` converges and is at most the sum over
`i ∈ s` of the sums of `g i` over `u i`. -/
theorem summable_and_tsum_indicator_le_sum (hf : ∀ a ∈ A, 0 ≤ f a)
    (hg0 : ∀ i ∈ s, ∀ a ∈ u i, 0 ≤ g i a) (hcov : ∀ a ∈ A, ∃ i ∈ s, a ∈ u i ∧ f a ≤ g i a)
    (hg : ∀ i ∈ s, Summable ((u i).indicator (g i))) :
    Summable (A.indicator f) ∧
      ∑' a, A.indicator f a ≤ ∑ i ∈ s, ∑' a, (u i).indicator (g i) a := by
  have h0 : ∀ i ∈ s, ∀ a, 0 ≤ (u i).indicator (g i) a := fun i hi a ↦
    Set.indicator_nonneg (hg0 i hi) a
  have hle : ∀ a, A.indicator f a ≤ ∑ i ∈ s, (u i).indicator (g i) a := fun a ↦ by
    by_cases ha : a ∈ A
    · obtain ⟨i, hi, hai, hfg⟩ := hcov a ha
      rw [Set.indicator_of_mem ha]
      refine hfg.trans ((le_of_eq ?_).trans (single_le_sum (fun j hj ↦ h0 j hj a) hi))
      exact (Set.indicator_of_mem hai _).symm
    · rw [Set.indicator_of_notMem ha]
      exact sum_nonneg fun i hi ↦ h0 i hi a
  have hS : Summable fun a ↦ ∑ i ∈ s, (u i).indicator (g i) a := summable_sum hg
  have hfS : Summable (A.indicator f) :=
    Summable.of_nonneg_of_le (fun a ↦ Set.indicator_nonneg hf a) hle hS
  exact ⟨hfS, (hfS.tsum_le_tsum hle hS).trans_eq (Summable.tsum_finsetSum hg)⟩

/-- **The union bound for series**: if `f ≥ 0` on the sets `u i`, `i ∈ s`, which cover `A`, and
the sum of `f` over each `u i` converges, then the sum of `f` over `A` converges and is at most
the sum over `i ∈ s` of the sums of `f` over `u i`. -/
theorem summable_and_tsum_indicator_le_sum_indicator (hf : ∀ i ∈ s, ∀ a ∈ u i, 0 ≤ f a)
    (hcov : ∀ a ∈ A, ∃ i ∈ s, a ∈ u i) (hs : ∀ i ∈ s, Summable ((u i).indicator f)) :
    Summable (A.indicator f) ∧
      ∑' a, A.indicator f a ≤ ∑ i ∈ s, ∑' a, (u i).indicator f a :=
  summable_and_tsum_indicator_le_sum (g := fun _ ↦ f)
    (fun a ha ↦ (hcov a ha).elim fun i hi ↦ hf i hi.1 a hi.2) hf
    (fun a ha ↦ (hcov a ha).imp fun _ hi ↦ ⟨hi.1, hi.2, le_rfl⟩) hs

/-- **Restriction of a series to a smaller set**: if `f ≥ 0` on `B` and the sum of `f` over `B`
converges, then for `A ⊆ B` the sum of `f` over `A` converges and is at most the sum over `B`. -/
theorem summable_and_tsum_indicator_le_of_subset {α : Type*} {A B : Set α} {f : α → ℝ}
    (hAB : A ⊆ B) (hf : ∀ a ∈ B, 0 ≤ f a) (hs : Summable (B.indicator f)) :
    Summable (A.indicator f) ∧ ∑' a, A.indicator f a ≤ ∑' a, B.indicator f a := by
  simpa only [sum_singleton] using summable_and_tsum_indicator_le_sum_indicator (s := {()})
    (u := fun _ ↦ B) (fun _ _ ↦ hf) (fun a ha ↦ ⟨(), mem_singleton_self _, hAB ha⟩) (fun _ _ ↦ hs)

/-- **Summability over a finite cover**: a nonnegative real function which is summable on each set
`s i` of a finite family covering its domain is summable. -/
theorem Summable.of_finite_cover {α ι : Type*} [Finite ι] {f : α → ℝ} (hf : 0 ≤ f)
    {s : ι → Set α} (hs : ∀ a, ∃ i, a ∈ s i) (h : ∀ i, Summable fun a : s i => f a) :
    Summable f := by
  have := Fintype.ofFinite ι
  have key := (summable_and_tsum_indicator_le_sum_indicator (A := Set.univ) (s := univ) (u := s)
    (fun _ _ a _ ↦ hf a) (fun a _ ↦ (hs a).imp fun i hi ↦ ⟨mem_univ i, hi⟩)
    fun i _ ↦ summable_subtype_iff_indicator.1 (h i)).1
  rwa [Set.indicator_univ] at key
