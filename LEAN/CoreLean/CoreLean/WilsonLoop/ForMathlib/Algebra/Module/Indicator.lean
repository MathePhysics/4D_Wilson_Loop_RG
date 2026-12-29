module

public import Mathlib.Algebra.Module.Basic

/-!
# The indicator of a multiple of a function

`Set.indicator_const_smul'`: `s.indicator (r • f) = r • s.indicator f`, the form with the scalar
multiplication of functions of `Set.indicator_const_smul` (which is stated with the multiples
`fun a ↦ r • f a`), as `Set.indicator_add'` is the form of `Set.indicator_add` with the sum of
functions.  With `Set.indicator_add'`, `Set.indicator_sub'` and `Set.indicator_neg'` it turns a
linear combination of indicators on the same set into the indicator of the combination.
-/

@[expose] public section

namespace Set

variable {α R M : Type*} [Zero M] [SMulZeroClass R M]

/-- The indicator of a multiple of a function is the multiple of its indicator
(`Set.indicator_const_smul` with the scalar multiplication of functions). -/
theorem indicator_const_smul' (s : Set α) (r : R) (f : α → M) :
    s.indicator (r • f) = r • s.indicator f :=
  indicator_const_smul s r f

end Set
