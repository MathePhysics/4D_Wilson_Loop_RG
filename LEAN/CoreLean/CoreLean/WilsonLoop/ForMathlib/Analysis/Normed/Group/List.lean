module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# The norm of the sum of a list

A sum of `k` terms of norm at most `B` has norm at most `k B`: the list analogue of
`norm_sum_le_of_le` with a constant bound.

## Main results

* `List.norm_sum_le_length_mul`: `‖l.sum‖ ≤ l.length * B` if every term has norm at most `B`;
  applied to the images of the elements of a list, it bounds the logarithm of the normalisation
  of a loop by its perimeter and its corners ([WL] `eq:normalisation-structure`, in
  `CoreLean.WilsonLoop.Coefficients.norm_logKappa_le`).

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/Normed/Group/Basic.lean`, next to
`norm_multiset_sum_le`.
-/

@[expose] public section

namespace List

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The norm of a sum of terms of norm at most `B` is at most the number of terms times `B`. -/
theorem norm_sum_le_length_mul {l : List E} {B : ℝ} (h : ∀ x ∈ l, ‖x‖ ≤ B) :
    ‖l.sum‖ ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [sum_cons, length_cons, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (norm_add_le a l.sum).trans (add_le_add (h a mem_cons_self)
      (ih fun x hx ↦ h x (mem_cons_of_mem a hx)))

end List
