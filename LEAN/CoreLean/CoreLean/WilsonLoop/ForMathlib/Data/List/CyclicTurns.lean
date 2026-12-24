module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Rotate

@[expose] public section

/-!
# The cyclic turns of a list

The cyclic turns of a list are the pairs `(x_i, x_{i+1})` of consecutive entries with
`x_i ≠ x_{i+1}`, the last entry followed by the first.  The corners of a lattice loop are the cyclic
turns of the orientations of its bonds ([WL], before `lem:corners`;
`CoreLean.WilsonLoop.Loop.corners_eq_cyclicTurns`).

## Main definitions

* `List.linearTurns`, `List.cyclicTurns`: the pairs of consecutive distinct entries, read along
  the list and cyclically.

## Main statements

* `List.cyclicTurns_flatMap_replicate`: repeating every entry of a list `r ≥ 1` times does not
  change its cyclic turns (the corners of a loop read on a finer lattice).
* `List.sum_map_flatMap_replicate`: repeating every entry `r` times multiplies a sum over the list
  by `r`.

A Mathlib candidate, for `Mathlib/Data/List/Rotate.lean`.
-/

namespace List

/-- Repeating every entry of a list `r` times multiplies the sum of a function over it by `r`. -/
theorem sum_map_flatMap_replicate {α M : Type*} [AddCommMonoid M] (f : α → M) (r : ℕ) :
    ∀ l : List α, ((l.flatMap fun x ↦ replicate r x).map f).sum = r • (l.map f).sum
  | [] => by simp
  | x :: l => by
    rw [flatMap_cons, map_append, sum_append, sum_map_flatMap_replicate f r l,
      map_replicate, sum_replicate, map_cons, sum_cons, nsmul_add]

variable {α : Type*} [DecidableEq α]

/-- The pairs of consecutive distinct entries of a list. -/
def linearTurns (w : List α) : List (α × α) :=
  (w.zip w.tail).filter fun p ↦ p.1 ≠ p.2

/-- **The cyclic turns of a list**: the pairs `(x_i, x_{i+1})` of consecutive entries, the last
entry followed by the first, with `x_i ≠ x_{i+1}`. -/
def cyclicTurns (l : List α) : List (α × α) :=
  (l.zip (l.rotate 1)).filter fun p ↦ p.1 ≠ p.2

@[simp]
theorem linearTurns_cons_cons (x y : α) (w : List α) :
    linearTurns (x :: y :: w) = (if x ≠ y then [(x, y)] else []) ++ linearTurns (y :: w) := by
  by_cases h : x = y <;> simp [linearTurns, h]

@[simp]
theorem linearTurns_singleton (x : α) : linearTurns [x] = [] := by
  simp [linearTurns]

/-- Repeating the first entry of a list does not change its turns. -/
theorem linearTurns_cons_replicate_append (x : α) (k : ℕ) (w : List α) :
    linearTurns (x :: (replicate k x ++ w)) = linearTurns (x :: w) := by
  induction k with
  | zero => simp
  | succ k ih => rw [replicate_succ, cons_append, linearTurns_cons_cons, ih]; simp

/-- Repeating every entry of a list `k + 1` times does not change its turns, before a last entry
`z`. -/
theorem linearTurns_flatMap_replicate_append (k : ℕ) (z : α) :
    ∀ l : List α, linearTurns ((l.flatMap fun x ↦ replicate (k + 1) x) ++ [z]) =
      linearTurns (l ++ [z])
  | [] => by simp
  | [x] => by
    simp only [flatMap_cons, flatMap_nil, append_nil, replicate_succ,
      cons_append, linearTurns_cons_replicate_append, nil_append]
  | x :: y :: l => by
    have ih := linearTurns_flatMap_replicate_append k z (y :: l)
    simp only [flatMap_cons, replicate_succ, cons_append, append_assoc,
      linearTurns_cons_replicate_append] at ih ⊢
    rw [linearTurns_cons_cons, linearTurns_cons_replicate_append, ih, linearTurns_cons_cons]

/-- The cyclic turns of `x :: l` are the turns of `x :: l` followed by `x`. -/
theorem cyclicTurns_cons (x : α) (l : List α) :
    cyclicTurns (x :: l) = linearTurns (x :: (l ++ [x])) := by
  have h := zip_append (l₁ := x :: l) (r₁ := [x]) (l₂ := l ++ [x]) (r₂ := []) (by simp)
  simp only [append_nil, zip_nil_right, cons_append] at h
  rw [cyclicTurns, linearTurns, rotate_cons_succ, rotate_zero, tail_cons, h]

/-- **Repeating every entry of a list `r ≥ 1` times does not change its cyclic turns.** -/
theorem cyclicTurns_flatMap_replicate {r : ℕ} (hr : 0 < r) (l : List α) :
    cyclicTurns (l.flatMap fun x ↦ replicate r x) = cyclicTurns l := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  cases l with
  | nil => simp [cyclicTurns]
  | cons x l =>
    have h := linearTurns_flatMap_replicate_append k x (x :: l)
    rw [flatMap_cons, replicate_succ, cons_append] at h ⊢
    rw [cyclicTurns_cons, cyclicTurns_cons]
    simpa only [cons_append, append_assoc] using h

end List
