module

public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

/-!
# Nonpositive integer powers are antitone

`x ↦ x ^ n` is nonincreasing on the positive elements of an ordered group with zero for every
integer `n ≤ 0`: the companion of Mathlib's `zpow_le_zpow_left₀` (`n ≥ 0`).  For `n = -2` it is
the monotonicity of the inverse square `g ↦ g⁻²` of a coupling in [WL].

## Main results

* `zpow_le_zpow_left_of_nonpos₀`: `b ^ n ≤ a ^ n` for `0 < a ≤ b` and `n ≤ 0`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Algebra/Order/GroupWithZero/Basic.lean`, next to
`zpow_le_zpow_left₀`.
-/

variable {G₀ : Type*} [GroupWithZero G₀] [PartialOrder G₀] [PosMulReflectLT G₀]
  [MulPosReflectLT G₀] [MulPosMono G₀] [ZeroLEOneClass G₀] {a b : G₀} {n : ℤ}

/-- `x ↦ x ^ n` is nonincreasing on the positive elements for `n ≤ 0`; the companion of
`zpow_le_zpow_left₀`. -/
theorem zpow_le_zpow_left_of_nonpos₀ (hn : n ≤ 0) (ha : 0 < a) (hab : a ≤ b) :
    b ^ n ≤ a ^ n := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℤ, 0 ≤ m ∧ n = -m := ⟨-n, by omega, by omega⟩
  rw [zpow_neg, zpow_neg]
  exact inv_anti₀ (zpow_pos ha m) (zpow_le_zpow_left₀ hm ha.le hab)
