module

public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Bounds on the signed representative in `ZMod`

The signed representative `a.valMinAbs` of `a : ZMod m` is the representative of least absolute
value: so the class of an integer `t` has a representative of absolute value at most `|t|`, and a
residue `z` with `|z.valMinAbs| ≤ r` moves into `[0, 2r]` when shifted by `r`, if `2r < m`.  These
place the sites within `r` of a site of the periodic lattice in a box which does not wrap around
the torus (`CoreLean.WilsonLoop.TorusSite.offset_le_of_isWithin`).

## Main results

* `ZMod.natAbs_valMinAbs_intCast_le`: `|(t : ZMod m).valMinAbs| ≤ |t|`.
* `ZMod.val_add_natCast_le_of_natAbs_valMinAbs_le`: `(z + r).val ≤ 2r` if `|z.valMinAbs| ≤ r` and
  `2r < m`.
* `ZMod.natAbs_valMinAbs_le_of_val_add_natCast_le`: conversely `|z.valMinAbs| ≤ max D r` if
  `(z + r).val ≤ D`.

## Implementation notes

Candidates for `Mathlib/Data/ZMod/ValMinAbs.lean`, next to `ZMod.natAbs_valMinAbs_le`.  They are
in their own file, apart from `CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs`, whose
downstream is large.
-/

@[expose] public section

namespace ZMod

/-- The representative of least absolute value of the class of an integer `t` modulo `m` is at
most `|t|` in absolute value. -/
theorem natAbs_valMinAbs_intCast_le {m : ℕ} [NeZero m] (t : ℤ) :
    (ZMod.valMinAbs (t : ZMod m)).natAbs ≤ t.natAbs :=
  ZMod.natAbs_min_of_le_div_two m _ t (by simp) (ZMod.natAbs_valMinAbs_le _)

/-- If `|z| ≤ r` and `2r < m`, then `z + r` has the value `≤ 2r` in `[0, m)`. -/
theorem val_add_natCast_le_of_natAbs_valMinAbs_le {m : ℕ} [NeZero m] {z : ZMod m} {r : ℕ}
    (hz : z.valMinAbs.natAbs ≤ r) (hr : 2 * r < m) : (z + (r : ZMod m)).val ≤ 2 * r := by
  have h : z + (r : ZMod m) = ((z.valMinAbs + r : ℤ) : ZMod m) := by simp
  have h₂ := ZMod.val_intCast (n := m) (z.valMinAbs + r)
  rw [← h, Int.emod_eq_of_lt (by omega) (by omega)] at h₂
  omega

/-- If `z + r` has the value `≤ D` in `[0, m)`, then `|z| ≤ max D r`: `z` is the class of the
integer `(z + r).val - r`. -/
theorem natAbs_valMinAbs_le_of_val_add_natCast_le {m : ℕ} [NeZero m] {z : ZMod m} {r D : ℕ}
    (h : (z + (r : ZMod m)).val ≤ D) : z.valMinAbs.natAbs ≤ max D r := by
  have hz : z = ((((z + (r : ZMod m)).val : ℤ) - r : ℤ) : ZMod m) := by simp
  rw [hz]
  refine (natAbs_valMinAbs_intCast_le _).trans ?_
  omega

end ZMod
