import Mathlib.Analysis.Normed.Ring.Basic

/-!
# The difference of two products in a normed ring

Two products of factors of norm at most `1` in a seminormed commutative ring differ by at most
the sum of the differences of their factors: `‖∏ a - ∏ b‖ ≤ ∑ ‖a i - b i‖`.

## Main results

* `Finset.norm_prod_sub_prod_le`: `‖∏_{i ∈ s} a i - ∏_{i ∈ s} b i‖ ≤ ∑_{i ∈ s} ‖a i - b i‖` if
  `‖a i‖, ‖b i‖ ≤ 1` on `s`.

## Implementation notes

The ordered version, with absolute values, is `Finset.abs_prod_sub_prod_le`
(`CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset`).

A Mathlib candidate, for `Mathlib/Analysis/Normed/Ring/Basic.lean`.
-/

namespace Finset

variable {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]

/-- The difference of two products of factors of norm at most `1` is at most the sum of the
differences of the factors. -/
theorem norm_prod_sub_prod_le (s : Finset ι) {a b : ι → R} (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [mem_cons, forall_eq_or_imp] at ha hb
    have hB : ‖∏ j ∈ s, b j‖ ≤ 1 :=
      prod_induction b (‖·‖ ≤ 1) (fun x y hx hy ↦ (norm_mul_le x y).trans
        ((mul_le_of_le_one_right (norm_nonneg x) hy).trans hx)) norm_one.le hb.2
    rw [prod_cons, prod_cons, sum_cons]
    calc ‖a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j‖
        = ‖(a i - b i) * ∏ j ∈ s, b j + a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)‖ := by
          congr 1
          ring
      _ ≤ ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ + ‖a i‖ * ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖a i - b i‖ + ∑ j ∈ s, ‖a j - b j‖ :=
          add_le_add (mul_le_of_le_one_right (norm_nonneg _) hB)
            ((mul_le_of_le_one_left (norm_nonneg _) ha.1).trans (ih ha.2 hb.2))

end Finset
