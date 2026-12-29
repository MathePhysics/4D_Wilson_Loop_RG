module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Counting and multiplying by the parts of a finite partition

For a finite partition `P` of a finite set `s`, the elements of `t ∩ s` and of `s \ t` are counted
part by part.  These sit next to Mathlib's `Finpartition.sum_card_parts`, the case `t = s`.  A
product over `s` is the product over the parts of the products over the parts.

A Mathlib candidate, for `Mathlib/Order/Partition/Finpartition.lean`.

## Main statements

* `Finpartition.sum_card_inter`: `∑_{p ∈ P} #(t ∩ p) = #(t ∩ s)`.
* `Finpartition.sum_card_sdiff`: `∑_{p ∈ P} #(p \ t) = #(s \ t)`.
* `Finpartition.prod_prod_parts`: `∏_{p ∈ P} ∏_{i ∈ p} f i = ∏_{i ∈ s} f i`.
-/

@[expose] public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) (t : Finset α)

/-- **The elements of `t ∩ s`, part by part**: `∑_{p ∈ P} #(t ∩ p) = #(t ∩ s)`. -/
theorem sum_card_inter : ∑ p ∈ P.parts, #(t ∩ p) = #(t ∩ s) := by
  rw [← card_biUnion (t := fun p ↦ t ∩ p) fun p hp q hq h ↦
      (P.disjoint hp hq h).mono inter_subset_right inter_subset_right, ← inter_biUnion]
  congr 2
  exact P.biUnion_parts

/-- **The elements of `s \ t`, part by part**: `∑_{p ∈ P} #(p \ t) = #(s \ t)`. -/
theorem sum_card_sdiff : ∑ p ∈ P.parts, #(p \ t) = #(s \ t) := by
  rw [← card_biUnion (t := fun p ↦ p \ t) fun p hp q hq h ↦
      (P.disjoint hp hq h).mono sdiff_subset sdiff_subset]
  congr 1
  ext x
  simp only [mem_biUnion, mem_sdiff]
  refine ⟨fun ⟨p, hp, hxp, hxt⟩ ↦ ⟨P.le hp hxp, hxt⟩, fun ⟨hxs, hxt⟩ ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := P.exists_mem hxs
  exact ⟨p, hp, hxp, hxt⟩

/-- **A product over `s` is the product over the parts of a finite partition of the products over
the parts.** -/
@[to_additive /-- **A sum over `s` is the sum over the parts of a finite partition of the sums over
the parts.** -/]
theorem prod_prod_parts {β : Type*} [CommMonoid β] (f : α → β) :
    ∏ p ∈ P.parts, ∏ i ∈ p, f i = ∏ i ∈ s, f i :=
  calc ∏ p ∈ P.parts, ∏ i ∈ p, f i = ∏ i ∈ P.parts.biUnion id, f i :=
        (prod_biUnion P.disjoint).symm
    _ = ∏ i ∈ s, f i := by rw [P.biUnion_parts]

end Finpartition
