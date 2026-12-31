module

public import CoreLean.WilsonLoop.Core.ProductLipschitz

/-!
# The remainder of the product of exponentials

For `Ψ(X, Y) = i⁻¹ log(e^{iX}e^{iY})` (`CoreLean.psi`) the remainder `Ψ(X, Y) - X - Y` is bounded by
the product of the norms of `X` and `Y` for matrices of norm at most `1/8`.  This is
`eq:product-lipschitz` (`norm_psi_sub_psi_sub_sub_le`) between `(0, Y)` and `(X, Y)`.

## Main statements

* `norm_psi_sub_sub_le_mul_mul`: `‖Ψ(X, Y) - Y - X‖ ≤ 64 ‖Y‖ ‖X‖`.
* `norm_psi_sub_right_le_mul`: `‖Ψ(X, Y) - Y‖ ≤ (1 + 64 ‖Y‖) ‖X‖`.

## References

* Core `lem:product`, `eq:product-lipschitz`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}

/-- **The remainder of `Ψ`**: `‖Ψ(X, Y) - Y - X‖ ≤ 64 ‖Y‖ ‖X‖` for `‖X‖, ‖Y‖ ≤ 1/8` (Core
`eq:product-lipschitz`). -/
theorem norm_psi_sub_sub_le_mul_mul (hX : ‖X‖ ≤ 1 / 8) (hY : ‖Y‖ ≤ 1 / 8) :
    ‖psi X Y - Y - X‖ ≤ 64 * (‖Y‖ * ‖X‖) := by
  simpa [psi_zero_left (hY.trans_lt (by norm_num))] using
    norm_psi_sub_psi_sub_sub_le (X := 0) (Y := Y) (by simp) hY hX hY

/-- `‖Ψ(X, Y) - Y‖ ≤ (1 + 64 ‖Y‖) ‖X‖` for `‖X‖, ‖Y‖ ≤ 1/8`. -/
theorem norm_psi_sub_right_le_mul (hX : ‖X‖ ≤ 1 / 8) (hY : ‖Y‖ ≤ 1 / 8) :
    ‖psi X Y - Y‖ ≤ (1 + 64 * ‖Y‖) * ‖X‖ := by
  linarith [norm_psi_sub_sub_le_mul_mul hX hY, norm_le_insert' (psi X Y - Y) X]

end CoreLean.WilsonLoop
