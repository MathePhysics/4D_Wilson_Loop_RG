module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exchanging a list product with a `Finset` product

`List.prod_map_finset_prod`: the product over a list of products over a `Finset` is the product
over the `Finset` of the products over the list (and `List.sum_map_finset_sum` for sums). It
exchanges the sum over the bonds or corners of a loop with the sum over the steps of the
normalisation ([WL] `prop:normalisation-structure`).

A Mathlib candidate, for `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`.
Upstream's `RGConstruction.lean` proves the additive case as a private lemma
(`RGConstruction.sum_list_map_sum`).
-/

@[expose] public section

/-- **Exchanging a list product with a `Finset` product**:
`∏_{x ∈ l} ∏_{i ∈ s} f x i = ∏_{i ∈ s} ∏_{x ∈ l} f x i`. -/
@[to_additive /-- **Exchanging a list sum with a `Finset` sum**:
`Σ_{x ∈ l} Σ_{i ∈ s} f x i = Σ_{i ∈ s} Σ_{x ∈ l} f x i`. -/]
theorem List.prod_map_finset_prod {α ι M : Type*} [CommMonoid M] (l : List α) (s : Finset ι)
    (f : α → ι → M) :
    (l.map fun x ↦ ∏ i ∈ s, f x i).prod = ∏ i ∈ s, (l.map fun x ↦ f x i).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Finset.prod_mul_distrib]
