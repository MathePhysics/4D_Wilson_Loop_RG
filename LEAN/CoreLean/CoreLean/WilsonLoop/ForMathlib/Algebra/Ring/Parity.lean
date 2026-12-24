module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Cast.Basic

@[expose] public section

/-!
# The half of an odd natural number

An odd `L` is `2 ⌊L/2⌋ + 1` (`Nat.two_mul_div_two_add_one_of_odd`).  This file adds the forms
of this identity used for the blocks of side `L = 2h + 1`, `h = L / 2`, of the Core's average.

## Main results

* `Nat.two_mul_cast_div_two_add_one_of_odd`: `2 ⌊L/2⌋ + 1 = L` read in any non-associative semiring.
* `Nat.four_mul_div_two_add_two_of_odd`: `4 ⌊L/2⌋ + 2 = 2L`.
* `Nat.four_mul_div_two_add_two_le_mul_iff`: `4 ⌊L/2⌋ + 2 ≤ L m ↔ 2 ≤ m`, the condition that two
  blocks of half-width `⌊L/2⌋` fit in a lattice of size `L m`.

## Implementation notes

`Nat.two_mul_cast_div_two_add_one_of_odd` is a candidate for Mathlib's
`Mathlib/Algebra/Ring/Parity.lean`, next to `Nat.two_mul_div_two_add_one_of_odd`.
-/

namespace Nat

/-- `2 ⌊n/2⌋ + 1 = n` for odd `n`, read in any non-associative semiring. -/
theorem two_mul_cast_div_two_add_one_of_odd {R : Type*} [NonAssocSemiring R] {n : ℕ}
    (h : Odd n) : 2 * ((n / 2 : ℕ) : R) + 1 = n := by
  rw [← cast_ofNat, ← cast_mul, ← cast_add_one, two_mul_div_two_add_one_of_odd h]

/-- `4 ⌊L/2⌋ + 2 = 2 L` for odd `L`. -/
theorem four_mul_div_two_add_two_of_odd {L : ℕ} (hL : Odd L) :
    4 * (L / 2) + 2 = 2 * L := by
  have := two_mul_div_two_add_one_of_odd hL
  omega

/-- For odd `L`, the condition `4h + 2 ≤ n` (two blocks of half-width `h = L / 2` fit in the
lattice, as in upstream's `BondHyp`) at `n = L m` is `m ≥ 2`. -/
theorem four_mul_div_two_add_two_le_mul_iff {L m : ℕ} (hL : Odd L) :
    4 * (L / 2) + 2 ≤ L * m ↔ 2 ≤ m := by
  rw [four_mul_div_two_add_two_of_odd hL, mul_comm 2 L]
  exact Nat.mul_le_mul_left_iff (by grind)

end Nat
