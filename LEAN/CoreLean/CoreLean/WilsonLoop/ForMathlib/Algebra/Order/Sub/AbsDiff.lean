module

public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.Nat.Dist

/-!
# The absolute difference in a canonically ordered monoid

In a canonically ordered additive monoid with an ordered subtraction (`ℕ`, `ℝ≥0`, `ℝ≥0∞`, …)
the truncated subtraction gives the absolute difference `absDiff a b = (a - b) + (b - a)` with
no case distinction: one of the two summands is `0` when `a` and `b` are comparable.  On `ℕ` it
is `Nat.dist`, on `ℝ≥0` it is `nndist`, and on `ℝ≥0∞` it is the convention of
[WL] `lem:soft-decomposition`(iii) for the differences `|f_□ - f'_□|` of two families of tests
with values in `[0, ∞]` (`0` if both numbers are infinite, `∞` if exactly one is; see
`CoreLean.WilsonLoop.ForMathlib.Basic.ENNReal.AbsDiff`).

## Main definitions

* `absDiff a b`: the number `(a - b) + (b - a)`.

## Main results

* `absDiff_comm`, `absDiff_self`, `absDiff_eq_zero`: `absDiff` is symmetric, and it vanishes
  exactly on the diagonal.
* `absDiff_of_le`, `absDiff_of_ge`, `absDiff_eq_max`: its value on comparable arguments.
* `absDiff_triangle`: the triangle inequality.
* `Nat.dist_eq_absDiff`: on `ℕ` it is `Nat.dist`.

## Implementation notes

The definition needs only `+` and `-`, so that it carries no unused instance arguments; its
lemmas assume a canonically ordered additive monoid with an ordered subtraction.

A Mathlib candidate, for `Mathlib/Algebra/Order/Sub/Basic.lean`; `Nat.dist` could then be
defined as `absDiff`.
-/

@[expose] public section

/-- The absolute difference `(a - b) + (b - a)`.  It is meant for canonically ordered additive
monoids with an ordered subtraction, such as `ℕ`, `ℝ≥0` and `ℝ≥0∞`, where `-` is the truncated
subtraction; in an additive group it is `0`. -/
def absDiff {α : Type*} [Add α] [Sub α] (a b : α) : α := (a - b) + (b - a)

theorem absDiff_comm {α : Type*} [AddCommMagma α] [Sub α] (a b : α) :
    absDiff a b = absDiff b a :=
  add_comm _ _

section Canonical

variable {α : Type*} [AddCommMonoid α] [PartialOrder α] [CanonicallyOrderedAdd α] [Sub α]
  [OrderedSub α] {a b c : α}

variable (a) in
@[simp]
theorem absDiff_self : absDiff a a = 0 := by simp [absDiff]

/-- `absDiff a b = b - a` for `a ≤ b`. -/
theorem absDiff_of_le (h : a ≤ b) : absDiff a b = b - a := by
  rw [absDiff, tsub_eq_zero_of_le h, zero_add]

/-- `absDiff a b = a - b` for `b ≤ a`. -/
theorem absDiff_of_ge (h : b ≤ a) : absDiff a b = a - b := by
  rw [absDiff, tsub_eq_zero_of_le h, add_zero]

@[simp]
theorem absDiff_eq_zero : absDiff a b = 0 ↔ a = b := by
  rw [absDiff, add_eq_zero, tsub_eq_zero_iff_le, tsub_eq_zero_iff_le, le_antisymm_iff]

/-- The triangle inequality for the absolute difference. -/
theorem absDiff_triangle : absDiff a c ≤ absDiff a b + absDiff b c := by
  calc a - c + (c - a) ≤ (a - b + (b - c)) + ((c - b) + (b - a)) :=
        add_le_add tsub_le_tsub_add_tsub tsub_le_tsub_add_tsub
    _ = absDiff a b + absDiff b c := by rw [add_comm (c - b), add_add_add_comm]; rfl

end Canonical

section Linear

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [CanonicallyOrderedAdd α] [Sub α]
  [OrderedSub α]

/-- In a linear order, `absDiff a b = max (a - b) (b - a)`. -/
theorem absDiff_eq_max (a b : α) : absDiff a b = max (a - b) (b - a) := by
  rcases le_total a b with h | h
  · rw [absDiff_of_le h, tsub_eq_zero_of_le h, max_eq_right zero_le]
  · rw [absDiff_of_ge h, tsub_eq_zero_of_le h, max_eq_left zero_le]

end Linear

/-- On `ℕ` the absolute difference is `Nat.dist`. -/
theorem Nat.dist_eq_absDiff (n m : ℕ) : Nat.dist n m = absDiff n m := rfl
