module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.LinearCombination

/-!
# Blocks of residues

In `ZMod n` with `n = L n'`, the residues `L a + r`, `a ∈ ZMod n'`, `r ∈ ℤ`, are the residues of
the blocks `L a + [-h, h]` when `L = 2h + 1`.  Two of them agree, with offsets at distance less
than `L`, only if their blocks and their offsets agree
(`ZMod.natCast_mul_val_add_intCast_eq_iff`): the blocks tile `ZMod n`.  The residue `L a` does
not depend on the representative of `a`: it is that of `L z` for every integer `z` with
`a = z mod n'` (`ZMod.natCast_mul_val_intCast`).

A Mathlib candidate, for `Mathlib/Data/ZMod/Basic.lean`.
-/

@[expose] public section

namespace ZMod

/-- **The blocks of length `L` tile `ZMod (L n')`**: `L a + r = L b + s` in `ZMod n`,
`n = L n'`, with `|r - s| < L`, holds only for `a = b` and `r = s`. -/
theorem natCast_mul_val_add_intCast_eq_iff {n L n' : ℕ} [NeZero n'] (hn : n = L * n')
    {a b : ZMod n'} {r s : ℤ} (hrs : |r - s| < L) :
    ((L * a.val : ℕ) : ZMod n) + r = ((L * b.val : ℕ) : ZMod n) + s ↔ a = b ∧ r = s := by
  refine ⟨fun e ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hd : ((L * n' : ℕ) : ℤ) ∣ L * ((a.val : ℤ) - b.val) + (r - s) := by
    rw [← hn, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at e ⊢
    linear_combination e
  have hL : (L : ℤ) ∣ r - s :=
    (Int.dvd_add_right (Dvd.intro _ rfl)).1 ((Dvd.intro _ (by push_cast; rfl)).trans hd)
  have hrs' : r - s = 0 := Int.eq_zero_of_abs_lt_dvd hL hrs
  refine ⟨?_, sub_eq_zero.1 hrs'⟩
  rw [hrs', add_zero, Nat.cast_mul] at hd
  have hL0 : (L : ℤ) ≠ 0 := ((abs_nonneg _).trans_lt hrs).ne'
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n').2 (Int.dvd_of_mul_dvd_mul_left hL0 hd)
  push_cast at h'
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at h'

/-- **`L a` in `ZMod (L n')` through any representative of `a`**: for `n = L n'` and an integer
`z`, the residue of `L` times the canonical representative of `z mod n'` is that of `L z`. -/
theorem natCast_mul_val_intCast {n L n' : ℕ} [NeZero n'] (hn : n = L * n') (z : ℤ) :
    ((L * (z : ZMod n').val : ℕ) : ZMod n) = ((L * z : ℤ) : ZMod n) := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, hn]
  push_cast
  rw [ZMod.val_intCast, ← mul_sub, Int.emod_def, sub_sub_cancel]
  exact mul_dvd_mul_left _ (dvd_mul_right _ _)

end ZMod
