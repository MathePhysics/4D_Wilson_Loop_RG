module

public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Rounding up to a power

In an archimedean ordered semiring, the least power of `y > 1` which is at least `x ≥ 1` is at
most `y x`: rounding up to a power of `y` costs at most a factor `y`.  It bounds a least power
`M = L^m` with a lower bound `M ≥ T` (a block size of the Core) by `L T`.

## Main statements

* `exists_le_pow_le_mul`: `x ≤ y^n ≤ y x` for some `n`.
-/

@[expose] public section

/-- **Rounding up to a power costs at most one factor**: for `1 ≤ x` and `1 < y` there is `n` with
`x ≤ y^n ≤ y x` (from `exists_nat_pow_near`). -/
theorem exists_le_pow_le_mul {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] [ExistsAddOfLE R] {x y : R} (hx : 1 ≤ x) (hy : 1 < y) :
    ∃ n : ℕ, x ≤ y ^ n ∧ y ^ n ≤ y * x := by
  obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near hx hy
  refine ⟨n + 1, h₂.le, ?_⟩
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hy.le)
