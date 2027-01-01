module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Lattice.Union

/-!
# The left and right parts of a union of finite sets of a sum type

`Finset.toLeft` and `Finset.toRight` of the union `s.sup f` of a family of finite sets of `α ⊕ β`
are the unions of the left and right parts of its members, disjoint if the members are; so a
product over the left or right part of the union of a pairwise disjoint family is the product of
the products over the parts of its members.  The constituents of a term of [WL]
`prop:regrouping` are such a sum type (members of a family on the left, occurrence vertices on the
right), and a family of groups is a family of finite sets of it.

## Main statements

* `Finset.toLeft_sup`, `Finset.toRight_sup`.
* `Finset.toLeft_empty`, `Finset.toRight_empty`.
* `Disjoint.toLeft`, `Disjoint.toRight`: the parts of disjoint sets are disjoint.
* `Finset.prod_toLeft_sup`, `Finset.prod_toRight_sup` (and their additive versions): products over
  the parts of the union of a pairwise disjoint family.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `prop:regrouping`.
-/

@[expose] public section

namespace Finset

variable {ι α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **The left part of a union** is the union of the left parts. -/
theorem toLeft_sup (s : Finset ι) (f : ι → Finset (α ⊕ β)) :
    (s.sup f).toLeft = s.sup fun i ↦ (f i).toLeft := by
  ext a
  simp

/-- **The right part of a union** is the union of the right parts. -/
theorem toRight_sup (s : Finset ι) (f : ι → Finset (α ⊕ β)) :
    (s.sup f).toRight = s.sup fun i ↦ (f i).toRight := by
  ext b
  simp

end Finset

namespace Disjoint

variable {α β : Type*} {u v : Finset (α ⊕ β)}

/-- **The left parts of disjoint sets are disjoint.** -/
theorem toLeft (h : Disjoint u v) : Disjoint u.toLeft v.toLeft :=
  Finset.disjoint_left.2 fun _ ha hb ↦
    Finset.disjoint_left.1 h (Finset.mem_toLeft.1 ha) (Finset.mem_toLeft.1 hb)

/-- **The right parts of disjoint sets are disjoint.** -/
theorem toRight (h : Disjoint u v) : Disjoint u.toRight v.toRight :=
  Finset.disjoint_left.2 fun _ ha hb ↦
    Finset.disjoint_left.1 h (Finset.mem_toRight.1 ha) (Finset.mem_toRight.1 hb)

end Disjoint

namespace Finset

variable {ι α β M : Type*} [CommMonoid M] {s : Finset ι} {f : ι → Finset (α ⊕ β)}

/-- The left part of the empty set is empty. -/
@[simp]
theorem toLeft_empty : (∅ : Finset (α ⊕ β)).toLeft = ∅ := by
  ext; simp

/-- The right part of the empty set is empty. -/
@[simp]
theorem toRight_empty : (∅ : Finset (α ⊕ β)).toRight = ∅ := by
  ext; simp

/-- **A product over the left part of the union of a pairwise disjoint family** is the product of
the products over the left parts of its members. -/
@[to_additive /-- **A sum over the left part of the union of a pairwise disjoint family** is the
sum of the sums over the left parts of its members. -/]
theorem prod_toLeft_sup [DecidableEq (α ⊕ β)] (h : (s : Set ι).PairwiseDisjoint f) (g : α → M) :
    ∏ a ∈ (s.sup f).toLeft, g a = ∏ i ∈ s, ∏ a ∈ (f i).toLeft, g a := by
  classical
  rw [← prod_biUnion fun i hi j hj hij ↦ Disjoint.toLeft (h hi hj hij)]
  congr 1
  ext a
  simp

/-- **A product over the right part of the union of a pairwise disjoint family** is the product of
the products over the right parts of its members. -/
@[to_additive /-- **A sum over the right part of the union of a pairwise disjoint family** is the
sum of the sums over the right parts of its members. -/]
theorem prod_toRight_sup [DecidableEq (α ⊕ β)] (h : (s : Set ι).PairwiseDisjoint f) (g : β → M) :
    ∏ b ∈ (s.sup f).toRight, g b = ∏ i ∈ s, ∏ b ∈ (f i).toRight, g b := by
  classical
  rw [← prod_biUnion fun i hi j hj hij ↦ Disjoint.toRight (h hi hj hij)]
  congr 1
  ext b
  simp

end Finset
