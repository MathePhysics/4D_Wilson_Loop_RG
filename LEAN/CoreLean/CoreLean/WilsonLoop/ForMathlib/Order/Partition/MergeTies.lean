module

public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.MergeClasses

/-!
# Tied elements and merge classes

For a merging condition `P : Set α →o Set α →o Prop`, monotone in both sets, call two elements
`a`, `b` *tied* if their singletons satisfy `P {a} {b}`.  Since `P` is monotone, the classes
containing two tied elements satisfy `P` as well, so tied elements of a finite set `s` lie in one
merge class of `s` (`Finset.mergeSetoid_of_apply_singleton`), and a member of a merge family
contains every element of the union to which one of its elements is tied
(`Finset.IsMergeFamily.mem_of_apply_singleton`).  In [WL] the ties are the cases (i)–(v) of
`def:groups-of-step`; the second statement makes a condition of validity of a term which asks for
a tied constituent (an old occurrence incompatible with *some* member) a condition on each group
alone.

These statements belong next to `Finset.mergeSetoid` in
`ForMathlib/Order/Partition/MergeClasses.lean`; they are here to spare the many dependents of that
file a rebuild.

## Main definitions

* `Finset.mergeComap f P`: a merging condition pulled back along a map, the restriction of a rule
  on the constituents of a term to a part of them (the members and the occurrence vertices).

## Main statements

* `Finset.mergeSetoid_of_apply_singleton`: two tied elements of `s` are related by the least
  relation closed under `P` on `s`.
* `Finset.IsMergeFamily.mem_of_apply_singleton`: a member of a merge family contains every element
  of the union to which one of its elements is tied.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:groups-of-step`,
  `prop:regrouping`.
-/

@[expose] public section

namespace Finset

variable {α : Type*} {P : Set α →o Set α →o Prop} {s : Finset α} {a b : α}

/-- **Tied elements lie in one class**: two elements of `s` whose singletons satisfy `P` are
related by the least relation closed under `P` on `s`, `P` being monotone. -/
theorem mergeSetoid_of_apply_singleton (ha : a ∈ s) (hb : b ∈ s) (h : P {a} {b}) :
    s.mergeSetoid P a b :=
  mergeSetoid_of_apply ha hb <| OrderHom.apply_mono
    (P.monotone (Set.singleton_subset_iff.2 (show a ∈ {x | x ∈ s ∧ s.mergeSetoid P a x} from
      ⟨ha, (s.mergeSetoid P).refl' a⟩)))
    (Set.singleton_subset_iff.2 (show b ∈ {x | x ∈ s ∧ s.mergeSetoid P b x} from
      ⟨hb, (s.mergeSetoid P).refl' b⟩)) h

/-- **A member of a merge family contains what its elements are tied to**: if `a` lies in the
member `A` and `b` in the union, with `P {a} {b}`, then `b ∈ A`, since distinct members do not
satisfy `P` and `P` is monotone.  A condition on an element which asks for a tied element of the
union is therefore a condition on its member alone ([WL] `prop:regrouping`: the validity of the
union of the data of compatible groups). -/
theorem IsMergeFamily.mem_of_apply_singleton [DecidableEq α] {S : Finset (Finset α)}
    (hS : IsMergeFamily P S) {A : Finset α} (hA : A ∈ S) (ha : a ∈ A) (hb : b ∈ S.sup id)
    (h : P {a} {b}) : b ∈ A := by
  obtain ⟨B, hB, hbB⟩ := mem_sup.1 hb
  obtain rfl | hAB := eq_or_ne A B
  · exact hbB
  · exact absurd (OrderHom.apply_mono (P.monotone (Set.singleton_subset_iff.2 (mem_coe.2 ha)))
      (Set.singleton_subset_iff.2 (mem_coe.2 hbB)) h) (hS.pairwise hA hB hAB).2

/-- **A merging condition pulled back along a map**: `A` and `B` satisfy it if their images do.
It is monotone in both sets.  For a map `α → β` of constituents (the members and the occurrence
vertices among all the constituents of a term), it restricts a rule on `β` to `α`. -/
def mergeComap {β : Type*} (f : α → β) (P : Set β →o Set β →o Prop) : Set α →o Set α →o Prop where
  toFun A :=
    { toFun B := P (f '' A) (f '' B)
      monotone' _ _ h := (P _).monotone (Set.image_mono h) }
  monotone' _ _ h _ := P.monotone (Set.image_mono h) _

@[simp]
theorem mergeComap_apply {β : Type*} (f : α → β) (P : Set β →o Set β →o Prop) (A B : Set α) :
    mergeComap f P A B ↔ P (f '' A) (f '' B) :=
  Iff.rfl

end Finset
