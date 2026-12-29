module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Sums and averages over a fundamental domain

## Main definitions

We use `AddAction.FundamentalChart` and the uniform average `Finset.expect`.

## Main statements

* `AddAction.FundamentalChart.sum_eq_card_smul_sum_of_invariant` computes the sum of an invariant
  function on any one fundamental domain.
* `AddAction.FundamentalChart.expect_eq_of_invariant` computes the average of an
  invariant function on any one fundamental domain.

## Implementation notes

The chart identifies the space with a product, on which the function depends on the second factor
only.

## References

* `Fintype.sum_prod_type` for the sum over a product.
-/

@[expose] public section

open Finset
open scoped BigOperators NNRat

namespace AddAction.FundamentalChart

variable {H D X M : Type*} [AddGroup H] [AddAction H X] [Fintype D] [Fintype X] [AddCommMonoid M]
  (c : FundamentalChart H D X)

/-- The sum of an invariant function is the order of the group times its sum over the fundamental
domain. -/
theorem sum_eq_card_smul_sum_of_invariant [Fintype H] (f : X → M)
    (hf : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    ∑ x, f x = Fintype.card H • ∑ t, f (c.equiv (0, t)) := by
  have h (g : H) (t : D) : f (c.equiv (g, t)) = f (c.equiv (0, t)) := by
    rw [c.equiv_eq_vadd g, hf]
  simp only [← c.equiv.sum_comp f, Fintype.sum_prod_type, h, sum_const, card_univ]

/-- The average of an invariant function is its average over the fundamental domain. -/
theorem expect_eq_of_invariant [Finite H] [Module ℚ≥0 M] (f : X → M)
    (hf : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    (𝔼 x, f x) = 𝔼 t, f (c.equiv (0, t)) := by
  let := Fintype.ofFinite H
  have hH : (Fintype.card H : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [expect, expect, c.sum_eq_card_smul_sum_of_invariant f hf, card_univ, card_univ,
    ← Fintype.card_congr c.equiv, Fintype.card_prod, ← Nat.cast_smul_eq_nsmul ℚ≥0, smul_smul,
    Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hH, one_mul]

end AddAction.FundamentalChart
