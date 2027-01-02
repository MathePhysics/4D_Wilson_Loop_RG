module

public import CoreLean.WilsonLoop.ForMathlib.Data.List.CyclicTurns

/-!
# The cyclic turns of a reversed list

Read backwards, a list has the same pairs of consecutive distinct entries, each pair in the
opposite order.  The cyclic turns (`List.cyclicTurns`) of a list and of its reversal start at
different entries, so the statement for them is up to a permutation.

## Main statements

* `List.cyclicTurns_map`: an injective map of the entries maps the cyclic turns.
* `List.cyclicTurns_reverse_perm`: the cyclic turns of the reversed list are those of the list,
  with the two entries exchanged, up to order.

A Mathlib candidate, with `List.cyclicTurns`.
-/

public section

namespace List

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- An injective map of the entries of a list maps its cyclic turns. -/
theorem cyclicTurns_map {f : α → β} (hf : Function.Injective f) (l : List α) :
    cyclicTurns (l.map f) = (cyclicTurns l).map (Prod.map f f) := by
  rw [cyclicTurns, cyclicTurns, ← map_rotate, zip_map, filter_map]
  simp [Function.comp_def, hf.eq_iff]

/-- Rotating a list by one entry permutes its cyclic turns. -/
theorem cyclicTurns_rotate_one_perm (l : List α) :
    (cyclicTurns (l.rotate 1)).Perm (cyclicTurns l) := by
  rw [cyclicTurns, cyclicTurns, zip, ← zipWith_rotate_distrib _ _ _ _ (by simp)]
  exact (rotate_perm _ 1).filter _

/-- The turns of the reversed list are the turns of the list, in the opposite order and with the
two entries exchanged. -/
theorem linearTurns_reverse (w : List α) :
    linearTurns w.reverse = ((linearTurns w).map Prod.swap).reverse := by
  have h : ∀ (x : α) (w : List α), linearTurns (w ++ [x]) =
      linearTurns w ++ (w.getLast?.toList.filter (· ≠ x)).map (·, x) := by
    intro x w
    induction w with
    | nil => simp [linearTurns]
    | cons y w ih =>
      cases w with
      | nil => by_cases hy : y = x <;> simp [hy]
      | cons z w => simpa using ih
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [reverse_cons, h, ih]
    cases w with
    | nil => simp [linearTurns]
    | cons y w => by_cases hy : x = y <;> simp [hy, eq_comm]

/-- **The cyclic turns of the reversed list** are the cyclic turns of the list with the two entries
exchanged, up to order. -/
theorem cyclicTurns_reverse_perm (l : List α) :
    (cyclicTurns l.reverse).Perm ((cyclicTurns l).map Prod.swap) := by
  cases l with
  | nil => simp [cyclicTurns]
  | cons x l =>
    have h : (x :: l).reverse = (x :: l.reverse).rotate 1 := by simp
    have h' : x :: (l.reverse ++ [x]) = (x :: (l ++ [x])).reverse := by simp
    rw [h]
    refine (cyclicTurns_rotate_one_perm _).trans ?_
    rw [cyclicTurns_cons, cyclicTurns_cons, h', linearTurns_reverse]
    exact reverse_perm _

end List
