module

public import CoreLean.WilsonLoop.Core.Scales

/-!
# The margins between the two block sizes

Core `def:parameters` requires `L² M₂ ≤ M`. The comparisons of the cubes of the tests
in `lem:box-plaquettes` and `lem:deviation-test-action` use this bound and its consequence
`9 M₂ ≤ M` for `L ≥ 3`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.CubeSystem

/-- `L² M₂ ≤ M` (Core, `def:parameters`: `eM₂ + 2 ≤ eM`). -/
theorem L_sq_mul_M₂_le_M (C : CubeSystem) : C.L ^ 2 * C.M₂ ≤ C.M := by
  rw [CubeSystem.M, CubeSystem.M₂, ← pow_add]
  exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)

/-- `9 M₂ ≤ M`: `L² M₂ ≤ M` and `L ≥ 3`. -/
theorem nine_mul_M₂_le_M (C : CubeSystem) : 9 * C.M₂ ≤ C.M := by
  have hL := C.three_le_L
  exact le_trans (Nat.mul_le_mul_right _ (by nlinarith)) C.L_sq_mul_M₂_le_M

end CoreLean.WilsonLoop.CubeSystem
