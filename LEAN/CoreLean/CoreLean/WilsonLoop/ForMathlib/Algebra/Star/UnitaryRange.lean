module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Star.Unitary

/-!
# The subgroup of the units with a unitary value

## Main statements

* `Unitary.mem_range_toUnits_iff`: a unit is in the range of the homomorphism
  `Unitary.toUnits : unitary R →* Rˣ` if and only if its value is unitary.  This is
  `Unitary.range_toUnits` for the subgroup.

Mathlib candidate, for `Mathlib/Algebra/Star/Unitary.lean`.
-/

@[expose] public section

namespace Unitary

variable {R : Type*} [Monoid R] [StarMul R]

/-- The units with a unitary value form the range of `Unitary.toUnits`. -/
@[simp]
theorem mem_range_toUnits_iff {u : Rˣ} :
    u ∈ (toUnits (R := R)).range ↔ (u : R) ∈ unitary R :=
  Set.ext_iff.1 range_toUnits u

end Unitary
