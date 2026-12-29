module

public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# The numbers between two numbers near a third

* `Set.abs_sub_le_of_mem_uIcc`: the numbers between two numbers within `r` of `c` are within `r`
  of `c`.

Mathlib candidate, for `Mathlib/Algebra/Order/Group/Pointwise/Interval.lean`, next to
`Set.abs_sub_left_of_mem_uIcc`.
-/

@[expose] public section

namespace Set

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a b c r x : α}

/-- The numbers between two numbers within `r` of `c` are within `r` of `c`. -/
theorem abs_sub_le_of_mem_uIcc (ha : |a - c| ≤ r) (hb : |b - c| ≤ r) (hx : x ∈ uIcc a b) :
    |x - c| ≤ r := by
  rw [abs_sub_comm, mem_Icc_iff_abs_le] at ha hb ⊢
  exact uIcc_subset_Icc ha hb hx

end Set
