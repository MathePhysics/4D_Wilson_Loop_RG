module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Rotate

/-!
# Rotating a list and replacing its elements by lists

For `f : α → List β`, replacing each element of a rotated list by its image is rotating the
list of the images by the length of the images of the elements moved to the end
(`List.flatMap_rotate`); hence `List.flatMap f` preserves the relation `~r` of being a rotation
(`List.IsRotated.flatMap`), as `List.map f` does (`List.IsRotated.map`).

## Main statements

* `List.flatMap_rotate`:
  `(l.rotate n).flatMap f = (l.flatMap f).rotate ((l.take (n % l.length)).flatMap f).length`.
* `List.IsRotated.flatMap`: `l ~r l' → l.flatMap f ~r l'.flatMap f`.
* `List.flatMap_flatten`: `L.flatten.flatMap f = (L.map (·.flatMap f)).flatten`.
* `List.getElem_rotate_finRange`: `((finRange n).rotate s)[j] = (j + s) % n`.

A Mathlib candidate, for `Mathlib/Data/List/Rotate.lean` (`List.flatMap_flatten` for
`Init/Data/List/Lemmas.lean`, next to `List.flatten_flatten`).

## References

* Used for the paths of a loop read on a finer lattice and for the arcs of a loop between its
  intervals, [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), before `def:loop-ensemble` and Section
  `sec:dressed-loops`.
-/

@[expose] public section

namespace List

variable {α β : Type*}

/-- Replacing the elements of a concatenation of lists by lists is concatenating the results. -/
theorem flatMap_flatten (L : List (List α)) (f : α → List β) :
    L.flatten.flatMap f = (L.map (·.flatMap f)).flatten := by
  rw [flatten_eq_flatMap, flatMap_assoc]
  rfl

/-- **Rotating, then replacing the elements by lists**, is replacing them and rotating by the
length of the images of the elements moved to the end. -/
theorem flatMap_rotate (l : List α) (f : α → List β) (n : ℕ) :
    (l.rotate n).flatMap f = (l.flatMap f).rotate ((l.take (n % l.length)).flatMap f).length := by
  have h := rotate_append_length_eq ((l.take (n % l.length)).flatMap f)
    ((l.drop (n % l.length)).flatMap f)
  rw [← flatMap_append, take_append_drop] at h
  rw [h, rotate_eq_drop_append_take_mod, flatMap_append]

/-- **Replacing the elements by lists preserves rotations.** -/
theorem IsRotated.flatMap {l l' : List α} (h : l ~r l') (f : α → List β) :
    l.flatMap f ~r l'.flatMap f := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨_, (flatMap_rotate l f n).symm⟩

/-- **The positions of `0, …, n - 1` read from `s`**: the `j`-th is `(j + s) % n`. -/
theorem getElem_rotate_finRange {n : ℕ} (s j : ℕ) (hj : j < ((finRange n).rotate s).length) :
    ((finRange n).rotate s)[j] = ⟨(j + s) % n, Nat.mod_lt _ (by simp at hj; omega)⟩ := by
  simp [getElem_rotate]

end List
