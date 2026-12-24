module

public import Mathlib.Data.List.SplitLengths

@[expose] public section

/-!
# The pieces of `List.splitLengths`

The piece `i` of `sz.splitLengths l` is the part of `l` of length `sz[i]` after the first
`sz[0] + ⋯ + sz[i-1]` elements (`List.getElem_splitLengths`), and splitting a concatenation at
the lengths of its parts gives the parts back (`List.splitLengths_map_length_flatten`).

A Mathlib candidate, for `Mathlib/Data/List/SplitLengths.lean`.

## References

* Used for the arcs of a loop between its intervals at given positions, [WL]
  (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`.
-/

namespace List

variable {α : Type*}

/-- **The pieces of `List.splitLengths`**: the piece `i` of `sz.splitLengths l` is the part of
`l` of length `sz[i]` after the first `(sz.take i).sum` elements. -/
theorem getElem_splitLengths (sz : List ℕ) (l : List α) (i : ℕ)
    (hi : i < (sz.splitLengths l).length) :
    (sz.splitLengths l)[i] =
      (l.drop (sz.take i).sum).take (sz[i]'(by simpa using hi)) := by
  induction sz generalizing l i with
  | nil => simp at hi
  | cons n sz ih =>
    cases i with
    | zero => simp [splitLengths_cons]
    | succ i =>
      simp only [splitLengths_cons, getElem_cons_succ, take_succ_cons, sum_cons]
      rw [ih]
      simp

/-- **Splitting a concatenation at the lengths of its parts** gives the parts back. -/
@[simp]
theorem splitLengths_map_length_flatten (L : List (List α)) :
    (L.map length).splitLengths L.flatten = L := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [splitLengths_cons, ih]

end List
