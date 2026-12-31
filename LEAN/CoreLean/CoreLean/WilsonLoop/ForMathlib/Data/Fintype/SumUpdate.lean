module

public import CoreLean.WilsonLoop.ForMathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Sums over the updates of a function at one point

`Fintype.sum_update_eq_card_smul`: the sum of `f (update x i t)` over all the functions `x` is
`|β i|` times the sum of `f` over the functions with the value `t` at `i`.

A Mathlib candidate, for `Mathlib/Data/Fintype/BigOperators.lean`, with the lemmas of
`ForMathlib/Data/Fintype/BigOperators.lean`, from which it is proved.
-/

@[expose] public section

namespace Fintype

/-- **A sum over the updates at one coordinate**: `Σ_x f (update x i t)` counts every function with
the value `t` at `i` as often as there are values at `i`. -/
theorem sum_update_eq_card_smul {ι M : Type*} [DecidableEq ι] [Fintype ι] {β : ι → Type*}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] [AddCommMonoid M] (i : ι) (t : β i)
    (f : (∀ j, β j) → M) :
    ∑ x, f (Function.update x i t) = Fintype.card (β i) • ∑ x with x i = t, f x := by
  have h (x : ∀ j, β j) : f (Function.update x i t) =
      ∑ p, if p i = t then if ∀ j ≠ i, x j = p j then f p else 0 else 0 := by
    rw [Finset.sum_eq_single (Function.update x i t)]
    · simp +contextual [Function.update_of_ne]
    · intro p _ hp
      split_ifs with h₁ h₂
      · exact absurd (Function.eq_update_iff.2 ⟨h₁, fun j hj ↦ (h₂ j hj).symm⟩) hp
      · rfl
      · rfl
    · simp
  rw [Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_comm, Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs
  · exact sum_ite_forall_ne_eq p i (f p)
  · simp

end Fintype
