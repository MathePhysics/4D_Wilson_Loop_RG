module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing the steps along a line

## Main statements

* `Finset.le_sum_range_of_step_le`: a function that loses at most `g x` in the step from `x`
  to `x + d`, and that vanishes after at most `ℓ` steps, is at most the sum of `g` over
  `ℓ` points of the line.

## Implementation notes

A rank with values in `ℕ`, which decreases as long as the function does not vanish, says that
the line leaves the support. The sum has a fixed length, so `g` has to be nonnegative also
beyond the support.
-/

@[expose] public section

namespace Finset

/-- Suppose that on the support of `f` the rank `r` is below `ℓ`, and that a step by `d` loses
at most `g` and decreases the rank as long as it stays in the support. Then `f x` is at most
the sum of the nonnegative costs `g` over the `ℓ` points `x, x + d, …`. -/
theorem le_sum_range_of_step_le {G M : Type*} [AddMonoid G] [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] {d : G} {r : G → ℕ} {f g : G → M} {ℓ : ℕ} (hg : ∀ x, 0 ≤ g x)
    (hr : ∀ x, f x ≠ 0 → r x < ℓ) (hd : ∀ x, f x ≠ 0 → f (x + d) ≠ 0 → r (x + d) < r x)
    (hf : ∀ x, f x ≠ 0 → f x ≤ f (x + d) + g x) (x : G) :
    f x ≤ ∑ i ∈ range ℓ, g (x + i • d) := by
  have hx := hr x
  clear hr
  induction ℓ generalizing x with
  | zero => simp [show f x = 0 from of_not_not fun hn ↦ Nat.not_lt_zero _ (hx hn)]
  | succ n ih =>
    by_cases hn : f x = 0
    · exact hn.le.trans (sum_nonneg fun _ _ ↦ hg _)
    rw [sum_range_succ']
    simp only [succ_nsmul', ← add_assoc, zero_nsmul, add_zero]
    exact (hf x hn).trans (add_le_add_left (ih (x + d) fun hy ↦
      (hd x hn hy).trans_le (Nat.le_of_lt_succ (hx hn))) _)

end Finset
