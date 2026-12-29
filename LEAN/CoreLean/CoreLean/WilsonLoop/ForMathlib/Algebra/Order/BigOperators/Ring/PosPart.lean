module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Tactic.Abel

/-!
# Positive parts of differences of weights

## Main results

* `smul_sub_smul_eq_min_smul_add_posPart` separates the common weight from the two
  positive parts in [WL] `eq:three-piece`.
* `Finset.posPart_prod_sub_prod_le` bounds the positive part by the sum of the absolute
  differences of the factors times the indicator of the support of the first product.
* `Finset.posPart_mul_prod_sub_mul_prod_le` allows any majorants of these differences and
  retains the common weight.

## Implementation notes

The absolute estimate is `Finset.abs_prod_sub_prod_le`. The real versions in
`CoreLean.Threshold.abs_prod_sub_prod_le` and `CoreLean.Blocks.DomSeq.abs_prod_sub_prod_le`
also bound the absolute difference. Taking the positive part in [WL] `lem:soft-shells`
allows us to keep the support of just one product.
-/

@[expose] public section

/-- [WL] `eq:three-piece` for modules over linearly ordered rings, in particular real and
complex normed spaces with real scalars. The coefficients need no sign or size restrictions. -/
theorem smul_sub_smul_eq_min_smul_add_posPart {R E : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [AddCommGroup E] [Module R E] (a b : R) (x y : E) :
    a • x - b • y = min a b • (x - y) + (a - b)⁺ • x - (b - a)⁺ • y := by
  have hp (u v : R) : (u - v)⁺ = u - min u v := by
    rw [inf_eq_sub_posPart_sub, sub_sub_cancel]
  rw [hp, hp b a, min_comm b a, smul_sub, sub_smul, sub_smul]
  abel

namespace Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The one-sided product estimate of [WL] `lem:soft-shells`. The product of the indicators
is the indicator that the first product is nonzero. Only the second family needs to be
nonnegative. -/
theorem posPart_prod_sub_prod_le (s : Finset ι) {a b : ι → R} (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1) :
    (∏ i ∈ s, a i - ∏ i ∈ s, b i)⁺ ≤
      (∑ i ∈ s, |a i - b i|) * ∏ i ∈ s, if a i ≠ 0 then 1 else 0 := by
  rw [prod_boole]
  split_ifs with h
  · rw [mul_one, posPart_def]
    exact (sup_le (le_abs_self _) (abs_nonneg _)).trans (abs_prod_sub_prod_le s ha fun i hi ↦
      (abs_of_nonneg (hb i hi).1).trans_le (hb i hi).2)
  · have hz : ∏ i ∈ s, a i = 0 := not_not.mp (mt prod_ne_zero_iff.mp h)
    rw [hz, mul_zero]
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr (prod_nonneg fun i hi ↦ (hb i hi).1))).le

/-- [WL] `eq:soft-shell-bound` for arbitrary factors with given error bounds. Each
factor may itself be a product or its complement. The product of the indicators is the
indicator that the first product is positive. Take `c = 1` if there are no common factors. -/
theorem posPart_mul_prod_sub_mul_prod_le (s : Finset ι) {a b ε : ι → R} {c : R} (hc : 0 ≤ c)
    (ha : ∀ i ∈ s, a i ∈ Set.Icc 0 1) (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1)
    (hε : ∀ i ∈ s, |a i - b i| ≤ ε i) :
    (c * ∏ i ∈ s, a i - c * ∏ i ∈ s, b i)⁺ ≤
      (∑ i ∈ s, ε i) * (c * ∏ i ∈ s, if 0 < a i then 1 else 0) := by
  have hs := s.posPart_prod_sub_prod_le
    (fun i hi ↦ (abs_of_nonneg (ha i hi).1).trans_le (ha i hi).2) hb
  have hpos (x : R) : (c * x)⁺ = c * x⁺ := by
    rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ hc, mul_zero]
  rw [← mul_sub, hpos, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (hs.trans ?_) hc
  refine (mul_le_mul_of_nonneg_right (sum_le_sum hε) (prod_nonneg fun i _ ↦ ?_)).trans_eq ?_
  · split_ifs <;> simp
  congr 1
  exact prod_congr rfl fun i hi ↦ if_congr (ha i hi).1.lt_iff_ne'.symm rfl rfl

end Finset
