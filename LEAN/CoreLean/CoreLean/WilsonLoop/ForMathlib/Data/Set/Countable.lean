module

public import Mathlib.Data.Set.Countable

/-!
# Countable sets — finite subsets

* `Set.Countable.setOf_finset_subset`: a countable set contains countably many `Finset`s.
-/

public section

/-- A countable set contains countably many finite sets
(`Set.countable_ofPred_finite_subset`, for `Finset`). -/
theorem Set.Countable.setOf_finset_subset {α : Type*} {S : Set α} (hS : S.Countable) :
    {T : Finset α | (T : Set α) ⊆ S}.Countable := by
  refine ((Set.countable_ofPred_finite_subset hS).preimage Finset.coe_injective).mono ?_
  exact fun T hT ↦ ⟨T.finite_toSet, hT⟩
