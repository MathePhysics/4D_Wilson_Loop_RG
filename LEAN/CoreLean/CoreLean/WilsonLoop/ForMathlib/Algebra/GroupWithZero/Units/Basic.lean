module

public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# `Ring.inverse` of a conjugate

`Ring.inverse` commutes with the conjugation by a unit: `(u a u⁻¹)⁻¹ʳ = u a⁻¹ʳ u⁻¹`, whether or not
`a` is a unit (both sides vanish when it is not).  This is the covariance of an inverse which is
defined totally, as the covariances and the compressed inverses of the Core are.

A Mathlib candidate, for `Mathlib/Algebra/GroupWithZero/Units/Basic.lean`.
-/

@[expose] public section

namespace Ring

variable {M₀ : Type*} [MonoidWithZero M₀]

/-- **`Ring.inverse` of a product with a unit on the left.** -/
theorem inverse_units_mul (u : M₀ˣ) (a : M₀) : inverse (↑u * a) = inverse a * ↑u⁻¹ := by
  rw [inverse_mul (.inl u.isUnit), inverse_unit]

/-- **`Ring.inverse` of a product with a unit on the right.** -/
theorem inverse_mul_units (a : M₀) (u : M₀ˣ) : inverse (a * ↑u) = ↑u⁻¹ * inverse a := by
  rw [inverse_mul (.inr u.isUnit), inverse_unit]

/-- **`Ring.inverse` commutes with the conjugation by a unit**: `(u a u⁻¹)⁻¹ʳ = u a⁻¹ʳ u⁻¹`, in a
monoid with zero.  Upstream's `CoreLean.PropagatorsCor.inverse_conj` is the case of a ring. -/
theorem inverse_units_conj (u : M₀ˣ) (a : M₀) :
    inverse (↑u * a * ↑u⁻¹) = ↑u * inverse a * ↑u⁻¹ := by
  rw [inverse_mul_units, inverse_units_mul, inv_inv, mul_assoc]

end Ring
