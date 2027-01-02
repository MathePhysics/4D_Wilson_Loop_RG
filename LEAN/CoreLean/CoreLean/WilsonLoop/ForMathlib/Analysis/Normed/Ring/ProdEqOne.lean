module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The linear part of a product of elements near `1`

In a seminormed ring, a product `u₁ ⋯ u_m` of elements near `1` is `1 + ∑ (u_l - 1)` up to an error
of second order.  If the product is `1`, the deviations `u_l - 1` therefore sum to an error of
second order.

## Main results

* `List.norm_prod_sub_one_sub_sum_le`: the error is at most `(1 + t)^m - 1 - m t`, if
  `‖u_l - 1‖ ≤ t`.
* `List.norm_sum_sub_one_le_of_prod_eq_one`: the case of a product equal to `1`.
* `List.norm_prod_sub_one_le_length_mul`, `List.norm_prod_sub_one_sub_sum_le_choose`: for factors
  of norm at most `1`, such as unitary matrices, the product is within `m t` of `1`, and the error
  is at most `(m choose 2) t²`, for every `t`.

## Implementation notes

The condition `‖1‖ = 1` is not needed, so the results hold also for the matrices of size `0`.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Ring/Basic.lean`.
-/

@[expose] public section

namespace List

variable {R : Type*} [SeminormedRing R] {l : List R} {t : ℝ}

/-- The second-order error of a product splits off the first factor. -/
private theorem prod_cons_sub_one_sub_sum (u : R) (l : List R) :
    (u :: l).prod - 1 - ((u :: l).map (· - 1)).sum =
      (u - 1) * (l.prod - 1) + (l.prod - 1 - (l.map (· - 1)).sum) := by
  rw [prod_cons, map_cons, sum_cons]
  noncomm_ring

/-- **The linear part of a product**: for `m` factors within `t` of `1`, the product differs from
`1 + ∑ (u_l - 1)` by at most `(1 + t)^m - 1 - m t`, the same expansion at the numbers `t`. -/
theorem norm_prod_sub_one_sub_sum_le (ht : ∀ u ∈ l, ‖u - 1‖ ≤ t) :
    ‖l.prod - 1 - (l.map (· - 1)).sum‖ ≤ (1 + t) ^ l.length - 1 - l.length * t := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [mem_cons, forall_eq_or_imp] at ht
    have ht₀ := (norm_nonneg _).trans ht.1
    rw [prod_cons_sub_one_sub_sum]
    calc _ ≤ ‖u - 1‖ * ‖l.prod - 1‖ + ‖l.prod - 1 - (l.map (· - 1)).sum‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ t * ((1 + t) ^ l.length - 1) + ((1 + t) ^ l.length - 1 - l.length * t) := by
          gcongr
          exacts [ht.1, norm_prod_sub_one_le_pow ht.2, ih ht.2]
      _ = _ := by rw [length_cons]; push_cast; ring

/-- **The deviations from `1` of factors with product `1`** sum to at most
`(1 + t)^m - 1 - m t`, a bound of second order in `t`. -/
theorem norm_sum_sub_one_le_of_prod_eq_one (hl : l.prod = 1) (ht : ∀ u ∈ l, ‖u - 1‖ ≤ t) :
    ‖(l.map (· - 1)).sum‖ ≤ (1 + t) ^ l.length - 1 - l.length * t := by
  simpa [hl] using norm_prod_sub_one_sub_sum_le ht

/-- A product of `m` factors of norm at most `1` within `t` of `1` is within `m t` of `1`. If
`‖1‖ = 1` this is the case `g = 1` of `List.norm_prod_map_sub_prod_map_le`. That lemma needs
`NormOneClass`, since it bounds the products of the `g l` by `1`; here the class is dropped, so that
the bound holds also for the matrices of size `0`. -/
theorem norm_prod_sub_one_le_length_mul (h1 : ∀ u ∈ l, ‖u‖ ≤ 1) (ht : ∀ u ∈ l, ‖u - 1‖ ≤ t) :
    ‖l.prod - 1‖ ≤ l.length * t := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [mem_cons, forall_eq_or_imp] at h1 ht
    rw [prod_cons, length_cons]
    push_cast
    linarith [norm_mul_sub_one_le_of_norm_le_one (b := l.prod) h1.1, ih h1.2 ht.2, ht.1]

/-- **The linear part of a product of factors of norm at most `1`**: for `m` factors within `t` of
`1`, the product differs from `1 + ∑ (u_l - 1)` by at most `(m choose 2) t²`. -/
theorem norm_prod_sub_one_sub_sum_le_choose (h1 : ∀ u ∈ l, ‖u‖ ≤ 1)
    (ht : ∀ u ∈ l, ‖u - 1‖ ≤ t) :
    ‖l.prod - 1 - (l.map (· - 1)).sum‖ ≤ l.length.choose 2 * t ^ 2 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [mem_cons, forall_eq_or_imp] at h1 ht
    have ht₀ := (norm_nonneg _).trans ht.1
    rw [prod_cons_sub_one_sub_sum]
    calc _ ≤ ‖u - 1‖ * ‖l.prod - 1‖ + ‖l.prod - 1 - (l.map (· - 1)).sum‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ t * (l.length * t) + l.length.choose 2 * t ^ 2 := by
          gcongr
          exacts [ht.1, norm_prod_sub_one_le_length_mul h1.2 ht.2, ih h1.2 ht.2]
      _ = _ := by
          rw [length_cons, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
          push_cast
          ring

end List
