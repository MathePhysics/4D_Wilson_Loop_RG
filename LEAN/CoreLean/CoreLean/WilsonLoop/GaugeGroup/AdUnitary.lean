module

public import CoreLean.CurrentExpansion
public import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary

/-!
# The adjoint actions of two unitary matrices

`‖Ad_W Z - Ad_{W'} Z‖ ≤ 2 ‖W - W'‖ ‖Z‖` for unitary `W`, `W'`, and its form for the exponentials of
self-adjoint matrices, `‖Ad_{e^{iX}} Z - Ad_{e^{iY}} Z‖ ≤ 2 ‖X - Y‖ ‖Z‖`, without a condition on
the size of `X` and `Y`.  This is the case of unitary matrices of `eq:adjoint-lipschitz` in Core
`lem:product`, which has the constant `8` for matrices of `𝔤^c` of norm at most `1/8`; upstream's
`CoreLean.norm_Ad_exp_sub_Ad_exp_le` has the constant `6` for matrices of norm at most `1/32`.

## References

* Core (`BALABAN_CORE.tex`), `lem:norms`, `lem:product`, `eq:adjoint-lipschitz`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths

/-- A unitary matrix has norm at most one; the norm is zero for `N = 0`.  It is the case of the
matrices of Mathlib's `CStarRing.norm_le_one_of_mem_unitary`, which our version does not have yet,
and becomes an alias of it at the next change of the version. -/
theorem LatticePaths.IsU.norm_le_one {W : GLN} (hW : IsU W) : ‖(W : Mat)‖ ≤ 1 := by
  rw [← mul_one (W : Mat), CStarRing.norm_mem_unitary_mul _ hW]
  exact opNorm_one_le

/-- **The adjoint actions of two unitary matrices**: `‖Ad_W Z - Ad_{W'} Z‖ ≤ 2 ‖W - W'‖ ‖Z‖`. -/
theorem norm_Ad_sub_Ad_le {W W' : GLN} (hW : IsU W) (hW' : IsU W') (Z : Mat) :
    ‖Ad W Z - Ad W' Z‖ ≤ 2 * ‖(W : Mat) - W'‖ * ‖Z‖ := by
  have e : Ad W Z - Ad W' Z = (W' : Mat) * (Ad (W'⁻¹ * W) Z - Z) * ((W'⁻¹ : GLN) : Mat) := by
    rw [← Ad.eq_1, Ad_sub, ← Ad_mul, mul_inv_cancel_left]
  have h1 : ‖((W'⁻¹ * W : GLN) : Mat) - 1‖ = ‖(W : Mat) - W'‖ := by
    rw [← CStarRing.norm_mem_unitary_mul _ hW', mul_sub, mul_one, ← Units.val_mul,
      mul_inv_cancel_left]
  rw [e, CStarRing.norm_mul_mem_unitary _ hW'.inv, CStarRing.norm_mem_unitary_mul _ hW', ← h1]
  refine (norm_Ad_sub_le _ _).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact (hW'.inv.mul hW).inv.norm_le_one

/-- **The adjoint actions of the exponentials of two self-adjoint matrices** (Core `lem:product`,
`eq:adjoint-lipschitz`): `‖Ad_{e^{iX}} Z - Ad_{e^{iY}} Z‖ ≤ 2 ‖X - Y‖ ‖Z‖`. -/
theorem norm_Ad_expU_sub_Ad_expU_le {X Y : Mat} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (Z : Mat) :
    ‖Ad (expU (Complex.I • X)) Z - Ad (expU (Complex.I • Y)) Z‖ ≤ 2 * ‖X - Y‖ * ‖Z‖ :=
  (norm_Ad_sub_Ad_le (isU_expU_I_smul hX) (isU_expU_I_smul hY) Z).trans
    (by gcongr; exact norm_expU_sub_expU_le hX hY)

/-- `‖Ad_{e^{iX}} Z - Z‖ ≤ 2 ‖X‖ ‖Z‖` for a self-adjoint `X`. -/
theorem norm_Ad_expU_sub_le {X : Mat} (hX : IsSelfAdjoint X) (Z : Mat) :
    ‖Ad (expU (Complex.I • X)) Z - Z‖ ≤ 2 * ‖X‖ * ‖Z‖ := by
  have e : expU (Complex.I • (0 : Mat)) = 1 := by ext1; simp
  simpa [e] using norm_Ad_expU_sub_Ad_expU_le hX (IsSelfAdjoint.zero Mat) Z

end CoreLean
