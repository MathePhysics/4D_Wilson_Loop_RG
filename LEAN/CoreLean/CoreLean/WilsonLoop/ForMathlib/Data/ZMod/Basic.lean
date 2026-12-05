import Mathlib.Data.ZMod.Basic

/-!
# The value of a predecessor in `ZMod`

For `a ≠ 0` in `ZMod m` the value of `a - 1` is one less than that of `a`.

## Main results

* `ZMod.val_sub_one_of_ne_zero`: `(a - 1).val = a.val - 1` for `a ≠ 0`.
* `ZMod.val_sub_one_lt`: `(a - 1).val < a.val` for `a ≠ 0`, the step towards the corner of a box
  of cubes (`CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_box`).

## Implementation notes

These are candidates for `Mathlib/Data/ZMod/Basic.lean`, next to `ZMod.val_sub` and
`ZMod.val_neg_of_ne_zero`.
-/

namespace ZMod

variable {m : ℕ} [NeZero m]

/-- The value of the predecessor of a nonzero residue is one less than its value. -/
theorem val_sub_one_of_ne_zero {a : ZMod m} (ha : a ≠ 0) : (a - 1).val = a.val - 1 := by
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ ha ((ZMod.val_eq_zero a).1 h)
  have hm : 1 < m := by
    by_contra hm
    have := a.val_lt
    omega
  have h1 : (1 : ZMod m).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.one_mod_eq_one.2 (by omega)]
  rw [ZMod.val_sub (by omega), h1]

/-- The value of the predecessor of a nonzero residue is smaller than its value. -/
theorem val_sub_one_lt {a : ZMod m} (ha : a ≠ 0) : (a - 1).val < a.val := by
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ ha ((ZMod.val_eq_zero a).1 h)
  rw [val_sub_one_of_ne_zero ha]
  omega

end ZMod
