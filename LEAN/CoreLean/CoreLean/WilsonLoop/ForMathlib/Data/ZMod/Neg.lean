module

public import Mathlib.Data.ZMod.Basic

/-!
# Reflection of residue representatives

`ZMod.val_neg_sub_one` describes how the involution `x ↦ -x - 1` reverses the order
of the representatives in `{0, …, n - 1}`.
-/

@[expose] public section

/-- For `x : ZMod n` with `n ≠ 0`, the representative of `-x - 1` is `n - 1 - x.val`. -/
theorem ZMod.val_neg_sub_one {n : ℕ} [NeZero n] (x : ZMod n) :
    (-x - 1).val = n - 1 - x.val := by
  have := x.val_lt
  rw [show -x - 1 = ((n - 1 - x.val : ℕ) : ZMod n) by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    simp [sub_eq_add_neg, add_comm], ZMod.val_natCast_of_lt (by omega)]
