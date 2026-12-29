module

public import Mathlib.Data.ZMod.Basic

/-!
# The value of a predecessor in `ZMod`, the reflection of an initial segment, and countability

For `a ≠ 0` in `ZMod m` the value of `a - 1` is one less than that of `a`.  The reflection
`t ↦ (l - 1) - t` maps the residues of value less than `l` onto themselves.

## Main results

* The instance `Countable (ZMod m)`, for every `m` (`ZMod 0 = ℤ`).
* `ZMod.val_sub_one_of_ne_zero`: `(a - 1).val = a.val - 1` for `a ≠ 0`.
* `ZMod.val_sub_one_lt`: `(a - 1).val < a.val` for `a ≠ 0`, the step towards the corner of a box
  of cubes (`CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_box`).
* `ZMod.val_natCast_sub_lt_iff`: `((l - 1) - t).val < l ↔ t.val < l`, the reflection of a box in
  a coordinate (`CoreLean.WilsonLoop.LatticeSymm.image_site_box`).

## Implementation notes

These are candidates for `Mathlib/Data/ZMod/Basic.lean`, next to `ZMod.val_sub` and
`ZMod.val_neg_of_ne_zero`, and to `ZMod.fintype` for the countability.
-/

@[expose] public section

namespace ZMod

/-- `ZMod m` is countable: it is `ℤ` for `m = 0` and finite otherwise. -/
instance countable : ∀ m, Countable (ZMod m)
  | 0 => inferInstanceAs (Countable ℤ)
  | _ + 1 => inferInstanceAs (Countable (Fin _))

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

/-- **The reflection `t ↦ (l - 1) - t` maps the residues of value less than `l` onto
themselves.** -/
theorem val_natCast_sub_lt_iff {l : ℕ} (t : ZMod m) :
    (((l - 1 : ℕ) : ZMod m) - t).val < l ↔ t.val < l := by
  suffices h : ∀ t : ZMod m, t.val < l → (((l - 1 : ℕ) : ZMod m) - t).val < l from
    ⟨fun h' ↦ by simpa using h _ h', h t⟩
  intro t ht
  rcases le_or_gt l m with hl | hl
  · rw [← ZMod.natCast_zmod_val t, ← Nat.cast_sub (by omega), ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · exact (ZMod.val_lt _).trans hl

end ZMod
