module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Series over subtypes of subtypes, and real series bounded in `ℝ≥0∞`

* `tsum_subtype_subtype`: a series over the elements of a subtype of `s` with a property `p` is
  the series of the indicator of `{x | x ∈ s ∧ p x}` (`tsum_subtype` twice).
* `ENNReal.summable_of_tsum_ofReal_ne_top`, `ENNReal.tsum_le_of_tsum_ofReal_le`: a nonnegative
  real series whose series of `ENNReal.ofReal` is finite converges, and if that series is at most
  `ENNReal.ofReal B`, `B ≥ 0`, its sum is at most `B`.  Sums of
  weights are bounded in `ℝ≥0∞`, where no summability is needed, and read in `ℝ` where a statement
  (the condition of Kotecký and Preiss) asks for a convergent real series.
* `ENNReal.tsum_indicator_le_sum_tsum_indicator`: the union bound with majorants in `ℝ≥0∞`, where
  it needs no summability (the real version is `summable_and_tsum_indicator_le_sum`).

Mathlib candidates, for `Mathlib/Topology/Algebra/InfiniteSum/Basic.lean` and
`Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean`.
-/

@[expose] public section

open scoped ENNReal

/-- **A series over a subtype of a subtype** is the series of the indicator of the intersection:
`Σ'_{x : {x : s // p x}} f x = Σ'_x {x | x ∈ s ∧ p x}.indicator f x`. -/
theorem tsum_subtype_subtype {α β : Type*} [AddCommMonoid α] [TopologicalSpace α] (s : Set β)
    (p : β → Prop) (f : β → α) :
    ∑' x : {x : s // p x}, f x = ∑' x, {x | x ∈ s ∧ p x}.indicator f x := by
  rw [← tsum_subtype]
  exact (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ s) p).tsum_eq (fun x ↦ f x)

/-- **A nonnegative real series whose series of `ENNReal.ofReal` is finite converges.** -/
theorem ENNReal.summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (h : ∑' a, ENNReal.ofReal (f a) ≠ ∞) : Summable f :=
  (ENNReal.summable_toReal h).congr fun a ↦ ENNReal.toReal_ofReal (hf a)

/-- **A real series bounded in `ℝ≥0∞`**: if `f ≥ 0` and `Σ' ENNReal.ofReal (f a) ≤ ENNReal.ofReal B`
with `B ≥ 0`, then `Σ' f ≤ B` (and `f` is summable, `ENNReal.summable_of_tsum_ofReal_ne_top`). -/
theorem ENNReal.tsum_le_of_tsum_ofReal_le {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) {B : ℝ}
    (hB : 0 ≤ B) (h : ∑' a, ENNReal.ofReal (f a) ≤ ENNReal.ofReal B) : ∑' a, f a ≤ B := by
  refine (ENNReal.ofReal_le_ofReal_iff hB).1 ?_
  rwa [ENNReal.ofReal_tsum_of_nonneg hf
    (summable_of_tsum_ofReal_ne_top hf (h.trans_lt ENNReal.ofReal_lt_top).ne)]

/-- **The union bound for series in `ℝ≥0∞`, with majorants**: if every point `a` of `A` lies in a
set `u i`, `i ∈ s`, with `f a ≤ g i a`, then the sum of `f` over `A` is at most the sum over `i ∈ s`
of the sums of `g i` over `u i`.  The real version, which needs summability, is
`summable_and_tsum_indicator_le_sum`. -/
theorem ENNReal.tsum_indicator_le_sum_tsum_indicator {α ι : Type*} {A : Set α} {u : ι → Set α}
    {s : Finset ι} {f : α → ℝ≥0∞} {g : ι → α → ℝ≥0∞}
    (hcov : ∀ a ∈ A, ∃ i ∈ s, a ∈ u i ∧ f a ≤ g i a) :
    ∑' a, A.indicator f a ≤ ∑ i ∈ s, ∑' a, (u i).indicator (g i) a := by
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ A
  · obtain ⟨i, hi, hai, hfg⟩ := hcov a ha
    rw [Set.indicator_of_mem ha]
    refine hfg.trans (le_of_eq_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hi))
    exact (Set.indicator_of_mem hai _).symm
  · simp [Set.indicator_of_notMem ha]
