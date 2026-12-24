module

public import CoreLean.WilsonLoop.Lattice

@[expose] public section

/-!
# The inclusion of a lattice in a finer one

The lattice with `n` sites per side is included in the lattice with `r n` sites per side by
multiplying the coordinates by `r` (`CoreLean.WilsonLoop.scaleSite`).  For `r > 0` the inclusion is
injective (`CoreLean.WilsonLoop.scaleSite_injective`): the translations of a coarse lattice act
freely on the bonds of a finer one.

## Main statements

* `CoreLean.WilsonLoop.scaleSite_injective`: the inclusion is injective.
-/

namespace CoreLean.WilsonLoop

variable {n : ℕ}

/-- **The inclusion of a lattice in a finer one is injective.** -/
theorem scaleSite_injective [NeZero n] {r : ℕ} (hr : 0 < r) :
    Function.Injective (scaleSite r : Site n → Site (r * n)) := by
  intro x y h
  funext μ
  have h1 := congrFun h μ
  simp only [scaleSite] at h1
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  have hx : r * (x μ).val < r * n := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr
  have hy : r * (y μ).val < r * n := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact ZMod.val_injective n (Nat.eq_of_mul_eq_mul_left hr h1)

end CoreLean.WilsonLoop
