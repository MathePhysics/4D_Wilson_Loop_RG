module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The left and right parts of a union of finite sets of a sum type

`Finset.toLeft` and `Finset.toRight` of the union `s.sup f` of a family of finite sets of `α ⊕ β`
are the unions of the left and right parts of its members.  The constituents of a term of [WL]
`prop:regrouping` are such a sum type (members of a family on the left, occurrence vertices on the
right), and a family of groups is a family of finite sets of it.

## Main statements

* `Finset.toLeft_sup`, `Finset.toRight_sup`.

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
