module

public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-!
# The cast `ℝ → ℂ` and sums over multisets

Mathlib has `Complex.ofReal_sum` and `Complex.ofReal_prod` for the sums and products over finite
sets; this file adds the sums over multisets, used for the eigenvalue angles of a matrix counted
with multiplicity ([WL], proof of `lem:near-one`).

A Mathlib candidate, for `Mathlib/Basic/Complex/BigOperators.lean`.
-/

namespace Complex

/-- The cast `ℝ → ℂ` commutes with the sums over multisets. -/
@[simp, norm_cast]
theorem ofReal_multiset_sum (s : Multiset ℝ) :
    ((s.sum : ℝ) : ℂ) = (s.map ((↑) : ℝ → ℂ)).sum :=
  map_multiset_sum ofRealHom s

end Complex
