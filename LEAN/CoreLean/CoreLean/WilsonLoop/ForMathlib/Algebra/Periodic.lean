module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-!
# Sums of a periodic function over several periods

The sum of a `p`-periodic function over `n p` consecutive points is `n` times its sum over `p`
of them (`Function.Periodic.sum_range_mul`). It shows that the mean of a periodic density over one
period does not depend on the multiple of the period over which it is taken, as for the line
coefficients of [WL] `eq:line-coefficient` and `eq:r-coefficients`.

A Mathlib candidate, for `Mathlib/Algebra/Ring/Periodic.lean`.
-/

open Finset

/-- **A sum over `n` periods**: if `f` is `p`-periodic, then
`Σ_{b < n p} f b = n • Σ_{b < p} f b`. -/
theorem Function.Periodic.sum_range_mul {α M : Type*} [Semiring α] [AddCommMonoid M]
    {f : α → M} {p : ℕ} (h : Function.Periodic f p) (n : ℕ) :
    ∑ b ∈ range (n * p), f b = n • ∑ b ∈ range p, f b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, succ_nsmul]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [add_comm, Nat.cast_add, Nat.cast_mul]
    exact h.nat_mul n b
