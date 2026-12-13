import Mathlib.Data.ZMod.ValMinAbs

/-!
# A step towards `0` of the signed representative in `ZMod`

The signed representative `a.valMinAbs ∈ (-n/2, n/2]` of `a : ZMod n` moves by one when `a` moves
by one towards `0`: `(a - 1).valMinAbs = a.valMinAbs - 1` if `a.valMinAbs > 0`, and
`(a + 1).valMinAbs = a.valMinAbs + 1` if `a.valMinAbs < 0`.  This is the step of the descent which
shows that the boxes of sites of the torus are connected
(`CoreLean.WilsonLoop.isConn_valMinAbs_box`).

## Main results

* `ZMod.valMinAbs_sub_one_of_pos`, `ZMod.valMinAbs_add_one_of_neg`.

## Implementation notes

These are candidates for `Mathlib/Data/ZMod/ValMinAbs.lean`, next to `ZMod.valMinAbs_spec`.
-/

namespace ZMod

variable {n : ℕ} [NeZero n] {a : ZMod n}

/-- **A residue with a positive signed representative, moved by `-1`**: the representative
moves by `-1`. -/
theorem valMinAbs_sub_one_of_pos (ha : 0 < a.valMinAbs) :
    (a - 1).valMinAbs = a.valMinAbs - 1 := by
  have hI := valMinAbs_mem_Ioc a
  rw [valMinAbs_spec]
  refine ⟨by simp, ?_⟩
  simp only [Set.mem_Ioc] at hI ⊢
  omega

/-- **A residue with a negative signed representative, moved by `+1`**: the representative
moves by `+1`. -/
theorem valMinAbs_add_one_of_neg (ha : a.valMinAbs < 0) :
    (a + 1).valMinAbs = a.valMinAbs + 1 := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hI := valMinAbs_mem_Ioc a
  rw [valMinAbs_spec]
  refine ⟨by simp, ?_⟩
  simp only [Set.mem_Ioc] at hI ⊢
  omega

end ZMod
