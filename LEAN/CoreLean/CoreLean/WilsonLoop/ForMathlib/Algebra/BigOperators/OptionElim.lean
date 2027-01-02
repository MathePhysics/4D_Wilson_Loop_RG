module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Function.Basic

/-!
# Products over an index type which meets each member once

A map `m : ι → Option J` enumerates `J` if every `j : J` is `some j = m i` for exactly one `i`; the
other indices have no member. The product of `f` over `J` is then a product over `ι`, in which an
index without a member counts `1` (`Fintype.prod_option_elim`, `Fintype.sum_option_elim`). Two
finite families can be indexed in this way by one type, for instance by a set which contains the
ranges of two injective maps (`Function.Injective.existsUnique_partialInv_eq_some`).

A Mathlib candidate.
-/

public section

/-- The product over `J` as a product over an index type which meets each member of `J` once; an
index without a member counts `1`. -/
@[to_additive /-- The sum over `J` as a sum over an index type which meets each member of `J` once;
an index without a member counts `0`. -/]
theorem Fintype.prod_option_elim {ι J M : Type*} [Fintype ι] [Fintype J] [CommMonoid M]
    (m : ι → Option J) (h : ∀ j, ∃! i, m i = some j) (f : J → M) :
    ∏ i, (m i).elim 1 f = ∏ j, f j := by
  choose e he hu using h
  have hinj : Function.Injective e := fun a b hab ↦
    Option.some.inj ((he a).symm.trans ((congrArg m hab).trans (he b)))
  refine (Fintype.prod_of_injective e hinj f _ (fun i hi ↦ ?_) fun j ↦ by simp [he j]).symm
  cases hm : m i with
  | none => rfl
  | some j => exact (hi ⟨j, (hu j i hm).symm⟩).elim

/-- On a set which contains its range, the partial inverse of an injective map takes each value
once. -/
theorem Function.Injective.existsUnique_partialInv_eq_some {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {s : Set β} (hs : Set.range f ⊆ s) (a : α) :
    ∃! b : s, Function.partialInv f b = some a :=
  ⟨⟨f a, hs ⟨a, rfl⟩⟩, Function.partialInv_left hf a,
    fun b hb ↦ Subtype.ext ((hf.isPartialInv a b).1 hb).symm⟩
