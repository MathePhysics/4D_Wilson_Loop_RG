module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Products and sums of translates on a finite group

## Main statements

* `Finset.prod_prod_mul_eq_prod_pow_card` and `Finset.sum_sum_add_eq_card_nsmul` count a
  family of right translates with multiplicity.

## Implementation notes

Exchange the products and use that each right translation permutes the group. The
group need not be commutative and the family of shifts need not be injective.

## References

* Core `lem:averaged-plaquettes` uses the family of shifts in a square on a torus.
-/

@[expose] public section

namespace Finset

/-- The product of a family of right translates over a finite group is the product
of the original function raised to the number of shifts, counted with multiplicity. -/
@[to_additive sum_sum_add_eq_card_nsmul
  /-- Summing a family of right translates over a finite group multiplies the sum by the
  number of shifts, counted with multiplicity (Core `lem:averaged-plaquettes`). -/]
theorem prod_prod_mul_eq_prod_pow_card {ι G M : Type*} [Group G] [Fintype G] [CommMonoid M]
    (t : Finset ι) (g : ι → G) (f : G → M) :
    ∏ z, ∏ s ∈ t, f (z * g s) = (∏ z, f z) ^ #t := by
  rw [prod_comm, ← prod_const]
  exact prod_congr rfl fun s _ ↦ Equiv.prod_comp (Equiv.mulRight (g s)) f

end Finset
