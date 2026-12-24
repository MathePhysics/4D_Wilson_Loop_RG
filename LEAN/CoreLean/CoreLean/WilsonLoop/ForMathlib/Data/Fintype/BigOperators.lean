module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Sums over the functions which agree with a given one away from a point

The functions `p : ∀ j, β j` with `p j = x j` for `j ≠ i` are the updates `Function.update x i t`,
one for each `t : β i` (`Fintype.sum_ite_forall_ne_eq_sum_update`); so a constant summed over
them is `|β i|` times the constant (`Fintype.sum_ite_forall_ne_eq`).

A Mathlib candidate, for `Mathlib/Data/Fintype/BigOperators.lean`.
-/

namespace Fintype

variable {ι M : Type*} [DecidableEq ι] [Fintype ι] {β : ι → Type*} [∀ j, Fintype (β j)]
  [AddCommMonoid M]

/-- **A sum over the functions agreeing with `x` away from `i` is a sum over the updates of `x`
at `i`**: `Σ_{p, p = x off i} f p = Σ_t f (update x i t)`. -/
theorem sum_ite_forall_ne_eq_sum_update (x : ∀ j, β j) (i : ι) (f : (∀ j, β j) → M)
    [DecidablePred fun p : ∀ j, β j ↦ ∀ j ≠ i, p j = x j] :
    ∑ p : ∀ j, β j, (if ∀ j ≠ i, p j = x j then f p else 0) =
      ∑ t : β i, f (Function.update x i t) := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun p : ∀ j, β j ↦ ∀ j ≠ i, p j = x j) =
      Finset.univ.image (Function.update x i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hp ↦ ⟨p i, (Function.eq_update_iff.2 ⟨rfl, hp⟩).symm⟩,
      by rintro ⟨t, rfl⟩ j hj; exact Function.update_of_ne hj _ _⟩
  rw [e, Finset.sum_image fun a _ b _ h ↦ Function.update_injective x i h]

/-- **The functions agreeing with `x` away from `i` are `|β i|` in number**: a constant `c` summed
over the functions `p` with `p j = x j` for every `j ≠ i` is `|β i| • c`. -/
theorem sum_ite_forall_ne_eq (x : ∀ j, β j) (i : ι) (c : M)
    [DecidablePred fun p : ∀ j, β j ↦ ∀ j ≠ i, p j = x j] :
    ∑ p : ∀ j, β j, (if ∀ j ≠ i, p j = x j then c else 0) = Fintype.card (β i) • c := by
  rw [sum_ite_forall_ne_eq_sum_update, Finset.sum_const, Finset.card_univ]

end Fintype
