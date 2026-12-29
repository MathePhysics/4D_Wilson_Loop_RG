module

public import Mathlib.Data.List.Range

/-!
# `List.range (m * n)` in blocks

The integers `t < m n` are the `n t₁ + t₂` with `t₁ < m` and `t₂ < n`, in this order, so
`List.range (m * n)` is the concatenation of `m` blocks of `n` consecutive integers.  It is the
list form of `Finset.prod_range_mul_eq_prod_prod`.  A path of the lattice refined twice, first `m`
and then `n` times, is refined once `n m` times by it.

A Mathlib candidate, for `Mathlib/Data/List/Range.lean`.

## Main statements

* `List.range_mul`: `range (m * n) = (range m).flatMap fun t₁ ↦ (range n).map (n * t₁ + ·)`.
-/

@[expose] public section

namespace List

/-- **`List.range (m * n)` in blocks**: `t = n t₁ + t₂` with `t₁ < m` and `t₂ < n`, in this
order. -/
theorem range_mul (m n : ℕ) :
    range (m * n) = (range m).flatMap fun t₁ ↦ (range n).map (n * t₁ + ·) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, range_add, ih, range_succ, flatMap_append]; simp [Nat.mul_comm]

end List
