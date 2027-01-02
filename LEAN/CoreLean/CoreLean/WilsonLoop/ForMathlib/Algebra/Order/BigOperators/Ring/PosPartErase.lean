module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.PosPart

/-!
# Marking one factor in a difference of products

## Main result

`Finset.posPart_prod_sub_prod_le_sum_erase` bounds the positive part of a product
difference by a sum over the changed factors. Each summand retains the values of
all the other factors of the first product. This keeps their weights in the excess
integrals of [WL] `eq:three-piece` and `thm:lf-comparison`.

## Implementation notes

Apply `posPart_mul_sub_mul_le` at each insertion. For a mark in the old set, the new
factor multiplies the old weight. This uses neither division nor an order on the
indices, and the factors need no upper bound.
-/

public section

namespace Finset

/-- A one-sided product bound for the propagation of Supplement `eq:excess-tests`
in `prop:two-run-density-operation`. When the factor at `i` changes, every factor
outside `i` is taken from `a`, even if some of those factors vanish. -/
theorem posPart_prod_sub_prod_le_sum_erase {ι R : Type*} [DecidableEq ι]
    [CommRing R] [LinearOrder R] [IsOrderedRing R]
    (s : Finset ι) {a b : ι → R} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)⁺ ≤
      ∑ i ∈ s, (a i - b i)⁺ * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [forall_mem_insert] at ha hb
    rw [prod_insert hk, prod_insert hk, sum_insert hk, erase_insert hk]
    refine (posPart_mul_sub_mul_le ha.1 hb.1 (prod_nonneg ha.2) (prod_nonneg hb.2)).trans ?_
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (ih ha.2 hb.2) ha.1).trans_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hk).symm,
      prod_insert (notMem_mono (erase_subset _ _) hk), mul_left_comm]

end Finset
