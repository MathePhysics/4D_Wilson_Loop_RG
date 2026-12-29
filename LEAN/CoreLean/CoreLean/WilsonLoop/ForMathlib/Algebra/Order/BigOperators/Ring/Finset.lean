module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The difference of two products in an ordered ring

Two products of factors of absolute value at most `1` differ by at most the sum of the
differences of their factors: `|∏ a - ∏ b| ≤ ∑ |a i - b i|`.  This is the estimate by which the
terms of a decomposition of unity depend continuously on its weights ([WL]
`lem:soft-decomposition`(iii), through `Finset.abs_powersetWeight_sub_le`).

## Main results

* `Finset.abs_prod_sub_prod_le`: `|∏_{i ∈ s} a i - ∏_{i ∈ s} b i| ≤ ∑_{i ∈ s} |a i - b i|` if
  `|a i|, |b i| ≤ 1` on `s`.

## Implementation notes

Upstream's CoreLean has two copies of the real case, for functions with values in `[0, 1]`:
`CoreLean.Threshold.abs_prod_sub_prod_le` (`ThresholdCutoff.lean`) and
`CoreLean.Blocks.DomSeq.abs_prod_sub_prod_le` (`BlockPartition.lean`).  The normed version is
`Finset.norm_prod_sub_prod_le` (`CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic`).

A Mathlib candidate, for `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`.
-/

@[expose] public section

namespace Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The difference of two products of factors of absolute value at most `1` is at most the sum
of the differences of the factors. -/
theorem abs_prod_sub_prod_le (s : Finset ι) {a b : ι → R} (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [mem_cons, forall_eq_or_imp] at ha hb
    have hB : |∏ j ∈ s, b j| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) hb.2
    rw [prod_cons, prod_cons, sum_cons]
    calc |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j|
        = |(a i - b i) * ∏ j ∈ s, b j + a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := by
          congr 1
          ring
      _ ≤ |a i - b i| * |∏ j ∈ s, b j| + |a i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |a i - b i| + ∑ j ∈ s, |a j - b j| :=
          add_le_add (mul_le_of_le_one_right (abs_nonneg _) hB)
            ((mul_le_of_le_one_left (abs_nonneg _) ha.1).trans (ih ha.2 hb.2))

end Finset
