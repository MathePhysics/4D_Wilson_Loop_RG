module

public import Mathlib.Algebra.GroupWithZero.Commute

/-!
# `Ring.inverse` commutes with what commutes with its argument

`Ring.inverse a` is the inverse of `a` if `a` is a unit and `0` otherwise; either way it commutes
with every element which commutes with `a`.  Mathlib has `Commute.ringInverse_ringInverse`, for
the inverses of two commuting elements, but not this one-sided form.

## Main statements

* `Commute.ringInverse_right`, `Commute.ringInverse_left`.
-/

@[expose] public section

variable {M₀ : Type*} [MonoidWithZero M₀] {a b : M₀}

/-- **`Ring.inverse` commutes with what commutes with its argument**: if `a` commutes with `b`,
it commutes with `Ring.inverse b` (the inverse of a unit, or `0`). -/
theorem Commute.ringInverse_right (h : Commute a b) : Commute a (Ring.inverse b) := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit _ hb]
    exact Commute.zero_right a

/-- **`Ring.inverse` commutes with what commutes with its argument**: if `a` commutes with `b`,
`Ring.inverse a` commutes with `b`. -/
theorem Commute.ringInverse_left (h : Commute a b) : Commute (Ring.inverse a) b :=
  (h.symm.ringInverse_right).symm
