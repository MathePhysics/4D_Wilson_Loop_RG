module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# The terms of order at most one in a product of sums

For nonnegative `a_i`, `d_i`, `r` the constant and the linear term in `r` of `∏ (a_i + r d_i)` are
together at most the product.  The linear term is a sum over the factor which is changed, and is
written in the two forms in use: with the conditional factor `if j = i then d i else a j`, as in
`ContinuousMultilinearMap.norm_image_sub_le'`, and with the product over `s.erase i`.

## Main statements

* `Finset.prod_add_mul_sum_le_prod_add_mul`: the form with the conditional factor.
* `Finset.prod_add_mul_sum_mul_prod_erase_le`: the form with the product over `s.erase i`.

## Implementation notes

Mathlib candidates, for `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`.

## References

[WL] `lem:pair-norm`(ii); Supplement `eq:attached-distance`.
-/

public section

namespace Finset

variable {ι R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R] [DecidableEq ι]

/-- The constant and linear terms in a product with nonnegative increments are bounded
by the full product ([WL] `lem:pair-norm`(ii)). The conditional factors match the terms in
`ContinuousMultilinearMap.norm_image_sub_le'`. -/
theorem prod_add_mul_sum_le_prod_add_mul (s : Finset ι) {a d : ι → R}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ i ∈ s, 0 ≤ d i) {r : R} (hr : 0 ≤ r) :
    (∏ j ∈ s, a j) + r * (∑ i ∈ s, ∏ j ∈ s, if j = i then d i else a j) ≤
      ∏ j ∈ s, (a j + r * d j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [mem_insert, forall_eq_or_imp] at ha hd
    have hprod : (∏ j ∈ s, if j = k then d k else a j) = ∏ j ∈ s, a j :=
      prod_congr rfl fun j hj ↦ ite_eq_right (ne_of_mem_of_not_mem hj hk)
    have hsum :
        (∑ i ∈ s, ∏ j ∈ insert k s, if j = i then d i else a j) =
          a k * (∑ i ∈ s, ∏ j ∈ s, if j = i then d i else a j) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [prod_insert hk, ite_eq_right (ne_of_mem_of_not_mem hi hk).symm]
    rw [prod_insert hk, sum_insert hk, prod_insert hk, ite_eq_left rfl, hprod, hsum,
      prod_insert hk, add_mul]
    have hle : (∏ j ∈ s, a j) ≤ ∏ j ∈ s, (a j + r * d j) :=
      prod_le_prod₀ ha.2 fun j hj ↦ le_add_of_nonneg_right (mul_nonneg hr (hd.2 j hj))
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih ha.2 hd.2) ha.1)
      (mul_le_mul_of_nonneg_left hle (mul_nonneg hr hd.1)))
    exact le_of_eq (by ring)

/-- The part of `∏ (m_i + z d_i)` of order at most one in `z` is at most the product: the form of
`Finset.prod_add_mul_sum_le_prod_add_mul` with the product over the unchanged factors. -/
theorem prod_add_mul_sum_mul_prod_erase_le (s : Finset ι) {m d : ι → R} {z : R} (hz : 0 ≤ z)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, 0 ≤ d i) :
    ∏ i ∈ s, m i + z * ∑ i ∈ s, d i * ∏ j ∈ s.erase i, m j ≤ ∏ i ∈ s, (m i + z * d i) := by
  refine le_of_eq_of_le ?_ (s.prod_add_mul_sum_le_prod_add_mul hm hd hz)
  congr 2
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← mul_prod_erase s _ hi, ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun j hj ↦ (ite_eq_right (ne_of_mem_erase hj)).symm

end Finset
