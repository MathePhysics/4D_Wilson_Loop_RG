module

public import CoreLean.WilsonLoop.Core.Scales

/-!
# Inequalities of the numbers of a system of cubes

Two inequalities of the numbers of a `CoreLean.WilsonLoop.CubeSystem` which many estimates of the
chain use: `M ≥ 1`, `R_j ≥ 1` and `M R_j ≥ 1` in the real numbers, and `m_𝕋 ≥ 2`.

## References

* Core, `def:lattices`, `def:parameters`.
-/

public section

namespace CoreLean.WilsonLoop

namespace CubeSystem

variable (C : CubeSystem)

/-- `M ≥ 1`, in the real numbers. -/
theorem one_le_cast_M : (1 : ℝ) ≤ C.M := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'

/-- `R_j ≥ 1`, in the real numbers. -/
theorem one_le_cast_R (j : ℕ) : (1 : ℝ) ≤ C.R j := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'

/-- `M R_j ≥ 1`, in the real numbers: the side of the cubes of `𝗋_j` in units of `a_j`. -/
theorem one_le_cast_M_mul_R (j : ℕ) : (1 : ℝ) ≤ C.M * C.R j :=
  one_le_mul_of_one_le_of_one_le C.one_le_cast_M (C.one_le_cast_R j)

/-- `m_𝕋 ≥ 2`, by `M ≥ L² M₂`. -/
theorem two_le_mT : 2 ≤ C.mT := by
  have := C.eM₂_add_two_le
  have := C.eM_le_mT
  omega

end CubeSystem

end CoreLean.WilsonLoop
