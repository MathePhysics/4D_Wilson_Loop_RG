module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Setoid.Partition

@[expose] public section

/-!
# The finite partition of an indexed partition

An indexed partition `P : IndexedPartition (fun a ↦ (t a : Set α))` of a finite type `α` into
finite sets `t a`, `a : κ` (Mathlib's `IndexedPartition`: the sets are nonempty, pairwise disjoint
and cover `α`), is a finite partition of `univ` whose parts are the sets `t a`
(`Finpartition.ofIndexed`), and `a ↦ t a` is a bijection of the index type onto its parts
(`Finpartition.equivPartsOfIndexed`).  This is `Finpartition.ofExistsUnique` for the image of
`t`, with the index of the parts kept.

A Mathlib candidate, for `Mathlib/Order/Partition/Finpartition.lean`.

## Main definitions

* `Finpartition.ofIndexed`: the finite partition of `univ` into the sets `t a`.
* `Finpartition.equivPartsOfIndexed`: the bijection `a ↦ t a` of the index type onto the parts.
* `Finpartition.toIndexedPartition`: conversely, the parts of a finite partition of `univ` as an
  indexed partition, indexed by themselves.

## Main statements

* `IndexedPartition.injective`: the sets of an indexed partition are distinct.
* `Finpartition.toIndexedPartition_index`: in the indexed partition of a finite partition, the
  index of an element is its part.
-/

open Finset

/-- **The sets of an indexed partition are distinct**, being nonempty and pairwise disjoint. -/
theorem IndexedPartition.injective {ι α : Type*} {s : ι → Set α} (P : IndexedPartition s) :
    Function.Injective s := fun _ _ h ↦ P.eq_of_mem (P.some_mem _) (h ▸ P.some_mem _)

namespace Finpartition

variable {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq α] {t : κ → Finset α}

/-- **The finite partition of an indexed partition**: the partition of `univ` into the sets `t a`,
for an indexed partition of `α` into the sets `t a`, `a : κ`. -/
@[simps! parts]
def ofIndexed (P : IndexedPartition fun a ↦ (t a : Set α)) : Finpartition (univ : Finset α) :=
  ofExistsUnique (univ.image t) (fun _ _ ↦ subset_univ _)
    (fun x _ ↦ ⟨t (P.index x), ⟨mem_image_of_mem t (mem_univ _), P.mem_index x⟩, by
      rintro _ ⟨hp, hxp⟩
      obtain ⟨b, -, rfl⟩ := mem_image.1 hp
      rw [P.eq_of_mem (s := fun a ↦ (t a : Set α)) hxp (P.mem_index x)]⟩)
    fun h₀ ↦ by
      obtain ⟨a, -, h₀⟩ := mem_image.1 h₀
      simpa [h₀] using P.some_mem a

/-- **The indices of an indexed partition are the parts of `ofIndexed`**: the bijection
`a ↦ t a`. -/
noncomputable def equivPartsOfIndexed (P : IndexedPartition fun a ↦ (t a : Set α)) :
    κ ≃ (ofIndexed P).parts :=
  Equiv.ofBijective (fun a ↦ ⟨t a, mem_image_of_mem t (mem_univ a)⟩)
    ⟨fun a b hab ↦ P.injective (congrArg ((↑) : Finset α → Set α) congr($hab.1)),
      fun p ↦ by
        obtain ⟨a, -, hp⟩ := mem_image.1 p.2
        exact ⟨a, Subtype.ext hp⟩⟩

@[simp]
theorem coe_equivPartsOfIndexed_apply (P : IndexedPartition fun a ↦ (t a : Set α)) (a : κ) :
    (equivPartsOfIndexed P a : Finset α) = t a :=
  rfl

/-- **The indexed partition of a finite partition**: the parts of a finite partition of `univ`,
indexed by themselves; the index of an element is its part. -/
noncomputable def toIndexedPartition (P : Finpartition (univ : Finset α)) :
    IndexedPartition fun S : P.parts ↦ (S.1 : Set α) :=
  .mk' _ (fun S S' h ↦ disjoint_coe.2 (P.disjoint S.2 S'.2 (Subtype.coe_ne_coe.2 h)))
    (fun S ↦ coe_nonempty.2 (P.nonempty_of_mem_parts S.2))
    fun x ↦ ⟨⟨_, P.part_mem.2 (mem_univ x)⟩, P.mem_part_self.2 (mem_univ x)⟩

/-- The index of an element in the indexed partition of a finite partition is its part. -/
@[simp]
theorem toIndexedPartition_index (P : Finpartition (univ : Finset α)) (x : α) :
    (P.toIndexedPartition.index x : Finset α) = P.part x :=
  (P.part_eq_of_mem (P.toIndexedPartition.index x).2
    (mem_coe.1 (P.toIndexedPartition.mem_index x))).symm

/-- The finite partition of the indexed partition of a finite partition is the partition. -/
@[simp]
theorem ofIndexed_toIndexedPartition (P : Finpartition (univ : Finset α)) :
    ofIndexed P.toIndexedPartition = P := by
  ext S
  simp

end Finpartition
