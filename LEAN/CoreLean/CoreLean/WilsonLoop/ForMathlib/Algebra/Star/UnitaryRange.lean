module

public import Mathlib.Algebra.Star.Unitary

/-!
# The units with a unitary value

## Main statements

* `Unitary.range_toUnits`: the range of the inclusion `Unitary.toUnits : unitary R → Rˣ` is the set
  of the units with a unitary value.
* `Unitary.mem_range_toUnits_iff`: a unit is in the range of the homomorphism
  `Unitary.toUnits : unitary R →* Rˣ` if and only if its value is unitary.  This is
  `Unitary.range_toUnits` for the subgroup.

Mathlib candidate, for `Mathlib/Algebra/Star/Unitary.lean`.
-/

@[expose] public section

namespace Unitary

variable {R : Type*} [Monoid R] [StarMul R]

/-- The range of `Unitary.toUnits` is the set of the units with a unitary value. -/
theorem range_toUnits : Set.range (toUnits : unitary R → Rˣ) = {u : Rˣ | (u : R) ∈ unitary R} :=
  Set.ext fun u ↦ ⟨by rintro ⟨v, rfl⟩; exact v.2, fun hu ↦ ⟨⟨u, hu⟩, Units.ext rfl⟩⟩

/-- The units with a unitary value form the range of `Unitary.toUnits`. -/
@[simp]
theorem mem_range_toUnits_iff {u : Rˣ} :
    u ∈ (toUnits (R := R)).range ↔ (u : R) ∈ unitary R :=
  Set.ext_iff.1 range_toUnits u

end Unitary
