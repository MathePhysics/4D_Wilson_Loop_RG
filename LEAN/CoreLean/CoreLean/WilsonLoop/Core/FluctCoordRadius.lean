module

public import CoreLean.WilsonLoop.Core.FluctuationCoordinates
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The radius of the coordinates of the fluctuation

The coordinates `Ψ(W, B̃)` of the fluctuation (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:fluctuation-coordinates`) are defined for `‖B̃‖_∞ ≤ a₈`, for the numbers `a₈` with
`(2 + 4 L³ C_ul) a₈ ≤ a₇` (`Core/FluctuationCoordinates.lean`).  This file gives the largest such
number, a function of `r_G` and `L` only, and compares it with the radii of the exponential chart
and of the logarithm.

## Main definitions

* `CoreLean.WilsonLoop.fluctCoordRadius`: the radius `a₈`.

## Main statements

* `CoreLean.WilsonLoop.mul_fluctCoordRadius_le`: the hypothesis of the coordinates on `a₈`.
* `CoreLean.WilsonLoop.fluctCoordRadius_le`, `fluctCoordRadius_lt_pi`: `a₈ ≤ r_G` and `a₈ < π`.
* `CoreLean.WilsonLoop.norm_val_logChart_le_fluctCoordRadius_div_four`: `‖(1/i) log W‖ ≤ a₈/4` for
  `‖W - 1‖ ≤ a₈/(2π)`.

## References

* Core, `thm:fluctuation-coordinates`, `lem:unit-average-bond`, `lem:logarithm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} (r : ℝ) (L : ℕ)

/-- **The radius `a₈` of the coordinates of the fluctuation** (Core,
`thm:fluctuation-coordinates`): `a₇/(2 + 4 L³ C_ul)`, the largest radius with
`(2 + 4 L³ C_ul) a₈ ≤ a₇`, the hypothesis on `a₈` of the coordinates
(`Core/FluctuationCoordinates.lean`), for the radius `a₇` (`unitFixedRadius`) and the constant
`C_ul` (`unitConst`) of `lem:unit-average-bond`. -/
def fluctCoordRadius : ℝ :=
  unitFixedRadius r L / (2 + 4 * L ^ 3 * unitConst r L)

variable {r L}

theorem fluctCoordRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < fluctCoordRadius r L :=
  div_pos (unitFixedRadius_pos hr hL) (by have := unitConst_pos hr hL; positivity)

/-- `(2 + 4 L³ C_ul) a₈ ≤ a₇`, the hypothesis of `thm:fluctuation-coordinates`. -/
theorem mul_fluctCoordRadius_le (hr : 0 < r) (hL : 0 < L) :
    (2 + 4 * L ^ 3 * unitConst r L) * fluctCoordRadius r L ≤ unitFixedRadius r L :=
  (mul_div_cancel₀ _ (by have := unitConst_pos hr hL; positivity)).le

theorem fluctCoordRadius_le_unitFixedRadius (hr : 0 < r) (hL : 0 < L) :
    fluctCoordRadius r L ≤ unitFixedRadius r L :=
  (le_mul_of_one_le_left (fluctCoordRadius_pos hr hL).le
    (by have := unitConst_pos hr hL; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3,
      mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3) this.le])).trans
    (mul_fluctCoordRadius_le hr hL)

/-- `a₈` is at most the radius `r` of the logarithm. -/
theorem fluctCoordRadius_le (hr : 0 < r) (hL : 0 < L) : fluctCoordRadius r L ≤ r := by
  have hu := unitRadius_pos hr hL
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  calc fluctCoordRadius r L
      ≤ unitFixedRadius r L := fluctCoordRadius_le_unitFixedRadius hr hL
    _ ≤ unitRadius r L / 2 := unitFixedRadius_le_unitRadius_div_two hr hL
    _ ≤ unitRadius r L := half_le_self hu.le
    _ ≤ r / (64 * L) := unitRadius_le hL
    _ ≤ r := div_le_self hr.le (by linarith)

/-- `a₈/(2π)` is at most the radius `r` of the logarithm. -/
theorem fluctCoordRadius_div_two_pi_le (hr : 0 < r) (hL : 0 < L) :
    fluctCoordRadius r L / (2 * Real.pi) ≤ r :=
  (div_le_self (fluctCoordRadius_pos hr hL).le (by linarith [Real.pi_gt_three])).trans
    (fluctCoordRadius_le hr hL)

/-- `a₈ < π`: the exponential chart is injective on the ball of the radius `a₈`. -/
theorem fluctCoordRadius_lt_pi (hr : 0 < r) (hL : 0 < L) : fluctCoordRadius r L < Real.pi :=
  (fluctCoordRadius_le_unitFixedRadius hr hL).trans_lt (unitFixedRadius_lt_pi hr hL)

/-- **`‖(1/i) log W‖ ≤ a₈/4` for `‖W - 1‖ ≤ a₈/(2π)`** (Core, `lem:logarithm`): the logarithm of a
deviation of this size is in the ball of the radius `a₈/4`, on which the image of the coordinates of
the fluctuation is described in `thm:fluctuation-coordinates`(ii). -/
theorem norm_val_logChart_le_fluctCoordRadius_div_four {G : GaugeGroup N} [CompactSpace G.carrier]
    (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : 0 < L) {W : G.carrier}
    (hW : ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      fluctCoordRadius r L / (2 * Real.pi)) :
    ‖LieSpace.val (LieSpace.logChart hG W)‖ ≤ fluctCoordRadius r L / 4 :=
  (LieSpace.norm_val_logChart_le hG hr
    (hW.trans (fluctCoordRadius_div_two_pi_le hr.pos hL))).trans <|
      (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq (by field_simp; ring)

end CoreLean.WilsonLoop
