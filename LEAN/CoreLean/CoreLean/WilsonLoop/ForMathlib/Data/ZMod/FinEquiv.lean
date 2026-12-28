module

public import Mathlib.Data.ZMod.Basic

/-!
# The values of the residues under `ZMod.finEquiv`

`ZMod.finEquiv P : Fin P ≃+* ZMod P` (for `P ≠ 0`) keeps the values: the value of the residue of
`x : Fin P` is `x`, and the inverse image of a residue has its value.  These transport statements
on arcs of `ZMod P` (`CoreLean.WilsonLoop.Cubes.arc`) to arcs of `Fin P`
(`CoreLean.WilsonLoop.CyclicArc`).

## Implementation notes

Candidates for `Mathlib/Data/ZMod/Basic.lean`, next to `ZMod.finEquiv`.
-/

@[expose] public section

namespace ZMod

variable {P : ℕ} [NeZero P]

/-- **`ZMod.finEquiv` keeps the values.** -/
@[simp]
theorem val_finEquiv (x : Fin P) : (finEquiv P x).val = x := by
  cases P with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

/-- **The inverse of `ZMod.finEquiv` keeps the values.** -/
@[simp]
theorem val_finEquiv_symm (z : ZMod P) : ((finEquiv P).symm z : ℕ) = z.val := by
  rw [← val_finEquiv, RingEquiv.apply_symm_apply]

end ZMod
