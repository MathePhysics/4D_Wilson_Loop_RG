import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Products in a normed ring: differences and deviations from `1`

Two products of factors of norm at most `1` in a seminormed commutative ring differ by at most
the sum of the differences of their factors: `‖∏ a - ∏ b‖ ≤ ∑ ‖a i - b i‖`.  In any seminormed
ring, commutative or not, a product deviates from `1` by at most
`∏ (1 + ‖W_l - 1‖) - 1` ([WL] `eq:product-deviation`).

## Main results

* `Finset.norm_prod_sub_prod_le`: `‖∏_{i ∈ s} a i - ∏_{i ∈ s} b i‖ ≤ ∑_{i ∈ s} ‖a i - b i‖` if
  `‖a i‖, ‖b i‖ ≤ 1` on `s`.
* `List.norm_prod_sub_one_le`: `‖W₁ ⋯ W_m - 1‖ ≤ ∏_l (1 + ‖W_l - 1‖) - 1`
  ([WL] `eq:product-deviation`), and `List.norm_prod_map_one_add_sub_one_le`, the same for
  `W_l = 1 + a_l`.
* `List.norm_prod_sub_one_le_pow`: `‖W₁ ⋯ W_m - 1‖ ≤ (1 + t)^m - 1` if `‖W_l - 1‖ ≤ t`.

## Implementation notes

The ordered version, with absolute values, is `Finset.abs_prod_sub_prod_le`
(`CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset`).

The product deviation is stated for lists, whose products need not commute, and with the
factor `‖W_l - 1‖ + 1` rather than `‖1‖`-dependent bounds, so that it holds in every seminormed
ring (also when `‖1‖ ≠ 1`, as for the matrices of size `0`).  Mathlib's
`Finset.norm_prod_one_add_sub_one_le` is the weaker bound `exp (∑ ‖a_i‖) - 1` in a normed
commutative ring.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Ring/Basic.lean`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:product-deviation`.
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

namespace List

variable {R : Type*} [SeminormedRing R]

/-- [WL] `eq:product-deviation`: a product deviates from `1` by at most
`∏_l (1 + ‖W_l - 1‖) - 1`. -/
theorem norm_prod_sub_one_le (l : List R) :
    ‖l.prod - 1‖ ≤ (l.map fun W ↦ 1 + ‖W - 1‖).prod - 1 := by
  induction l with
  | nil => simp
  | cons W l ih =>
    rw [prod_cons, map_cons, prod_cons]
    calc ‖W * l.prod - 1‖ = ‖(W - 1) * (l.prod - 1) + (W - 1) + (l.prod - 1)‖ := by
          congr 1
          noncomm_ring
      _ ≤ ‖W - 1‖ * ‖l.prod - 1‖ + ‖W - 1‖ + ‖l.prod - 1‖ :=
          (norm_add₃_le).trans (by gcongr; exact norm_mul_le _ _)
      _ = (1 + ‖W - 1‖) * (1 + ‖l.prod - 1‖) - 1 := by ring
      _ ≤ (1 + ‖W - 1‖) * (l.map fun W ↦ 1 + ‖W - 1‖).prod - 1 := by
          gcongr
          linarith

/-- [WL] `eq:product-deviation` in the form `‖∏_l (1 + a_l) - 1‖ ≤ ∏_l (1 + ‖a_l‖) - 1`. -/
theorem norm_prod_map_one_add_sub_one_le (l : List R) :
    ‖(l.map (1 + ·)).prod - 1‖ ≤ (l.map fun a ↦ 1 + ‖a‖).prod - 1 := by
  have h := norm_prod_sub_one_le (l.map (1 + ·))
  rw [map_map] at h
  convert h using 4
  funext a
  simp

/-- A product of `m` factors within `t` of `1` is within `(1 + t)^m - 1` of `1`. -/
theorem norm_prod_sub_one_le_pow {l : List R} {t : ℝ} (h : ∀ W ∈ l, ‖W - 1‖ ≤ t) :
    ‖l.prod - 1‖ ≤ (1 + t) ^ l.length - 1 := by
  refine (norm_prod_sub_one_le l).trans (sub_le_sub_right ?_ 1)
  induction l with
  | nil => simp
  | cons W l ih =>
    simp only [mem_cons, forall_eq_or_imp] at h
    rw [map_cons, prod_cons, length_cons, pow_succ']
    exact mul_le_mul (by linarith [h.1]) (ih h.2)
      (prod_nonneg fun x hx ↦ by obtain ⟨V, -, rfl⟩ := mem_map.1 hx; positivity)
      (by linarith [h.1, norm_nonneg (W - 1)])

end List
