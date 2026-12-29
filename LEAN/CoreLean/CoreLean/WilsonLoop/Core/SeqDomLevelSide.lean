module

public import CoreLean.SequenceAverages

/-!
# The side of a torus and the spacings of the levels in the units of a level

For upstream's sequence of domains `S : SeqDom` (Core `def:lattices`), the side `ℓ_𝕋 = 2L^{m_𝕋}`
of the torus is `n a_j`, with `n = nn (hS S) m_𝕋 k j` the number of sites per side of the lattice
`T^{(j)}` and `a_j` its spacing.

## Main statements

* `CoreLean.Lattices.SeqDom.natCast_nn_mul_sp`: `ℓ_𝕋 = n a_j`.
* `CoreLean.SequenceAverages.sp_div_a0`: `a_j / a_0 = L^j`.

## Implementation notes

Upstream proves the same identity twice, as `RetainedSmallField.nn_mul_sp` and
`RetainedSmallField.nn_eq_ell`, in modules far downstream of the definitions of `nn`, `ellT` and
`sp`; this file states it with the imports of the definitions only.

## References

* Core `def:lattices`.
-/

@[expose] public section

namespace CoreLean.Lattices.SeqDom

open MultiscaleAverages SequenceAverages

/-- **`ℓ_𝕋 = n a_j`**: the side of the torus is the number `n = nn (hS S) m_𝕋 k j` of sites per side
of `T^{(j)}` times the spacing `a_j` (Core `def:lattices`). -/
theorem natCast_nn_mul_sp (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) :
    ((nn (hS S) S.mT S.k j : ℕ) : ℝ) * sp S.L S.k j = ellT S.L S.mT := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  unfold nn ellT sp eta
  rw [← L_eq S]
  push_cast
  rw [pow_add, show (S.L : ℝ) ^ S.k = (S.L : ℝ) ^ (S.k - j) * (S.L : ℝ) ^ j by
    rw [← pow_add, Nat.sub_add_cancel hj]]
  field_simp

end CoreLean.Lattices.SeqDom

/-- **`a_j / a_0 = L^j`**: the spacing of `T^{(j)}` in the units of the fine lattice (Core
`def:lattices`). -/
theorem CoreLean.SequenceAverages.sp_div_a0 (S : Lattices.SeqDom) (j : ℕ) :
    Lattices.sp S.L S.k j / a0 S = (S.L : ℝ) ^ j := by
  rw [show Lattices.sp S.L S.k j = (S.L : ℝ) ^ j * a0 S by simp [Lattices.sp, a0], mul_div_assoc,
    div_self (a0_pos S).ne', mul_one]
