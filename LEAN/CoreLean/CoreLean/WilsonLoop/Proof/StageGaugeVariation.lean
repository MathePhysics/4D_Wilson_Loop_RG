module

public import CoreLean.WilsonLoop.Core.PlaquetteIncrement
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzMixedIncrement

/-!
# The second-order change of the gauge action between two axial references

In a treated component of the two-run comparison (Supplement, `sec:two-run-density-operation`,
"The stages in a treated component") the gauge fixing at a stage reads the mean transport
`T(R, P)` of the reconstructed field `e^{iI(R, P)} R`, through the gauge action `1 - Re tr T` at a
site.  For the two axial references `R_A`, `R_B` one has `T(R_A, 0) = T(R_B, 0) = 1`
(Core, `cor:label-data-orders`).  The mixed derivative bound for `T(R, P) - T(R, 0)` bounds the
difference of the two transports by `C ‖P‖ ‖R_B - R_A‖`, the lemma of Schwarz in `P` bounds the size
of each by `C ‖P‖`, and since the gauge action vanishes to second order at the identity its
difference per site is at most `C ‖P‖² ‖R_B - R_A‖`.  With `‖P‖ ≤ δ'_j` and `‖R_B - R_A‖ ≤ ξ_n`
(`eq:stage-iteration`) this is the bound `C (δ'_j)² ξ_n` used for `eq:gauge-exp-change`: the factor
`(δ'_j)²` cancels the inverse squared coupling of the gauge fixing.

## Main statements

* `CoreLean.WilsonLoop.abs_one_sub_re_ntr_sub_le`: for unitary `A, B`,
  `|(1 - Re tr A) - (1 - Re tr B)| ≤ ½ (‖A - 1‖ + ‖B - 1‖) ‖A - B‖`.
* `CoreLean.WilsonLoop.abs_gaugeAction_sub_le_of_transport`: the change of the gauge action
  between two references at which the transport at zero fluctuation is the identity,
  `≤ (2M² / (r s²)) ‖z‖² ‖y - x‖`.

## Implementation notes

The transport is an arbitrary holomorphic matrix-valued `T` on a product of balls, within `M` of
the identity in the operator norm.  Unitarity is asked only of the two evaluated matrices
`T(x, z)`, `T(y, z)`, and `T(·, 0) = 1` only at the two references `x, y`: the holomorphic
continuation of the transport need not be in axial gauge off these two points.
-/

public section

open Matrix Metric Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The gauge action vanishes to second order** (Core, `eq:plaquette-norm`): for unitary `A, B`,
`|(1 - Re tr A) - (1 - Re tr B)| ≤ ½ (‖A - 1‖ + ‖B - 1‖) ‖A - B‖`, in the operator norm. -/
theorem abs_one_sub_re_ntr_sub_le [NeZero N] {A B : Mat} (hA : A ∈ unitaryGroup (Fin N) ℂ)
    (hB : B ∈ unitaryGroup (Fin N) ℂ) :
    |(1 - (ntr A).re) - (1 - (ntr B).re)| ≤ (‖A - 1‖ + ‖B - 1‖) * ‖A - B‖ / 2 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h := abs_hs_sq_sub_hs_sq_le (A - 1) (B - 1)
  rw [sub_sub_sub_cancel_right] at h
  rw [plaquette_norm hN A hA, plaquette_norm hN B hB, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * |hs (A - 1) ^ 2 - hs (B - 1) ^ 2|
      ≤ 1 / 2 * (hs (A - B) * (hs (A - 1) + hs (B - 1))) := by gcongr
    _ ≤ 1 / 2 * (‖A - B‖ * (‖A - 1‖ + ‖B - 1‖)) := by
        gcongr
        · exact add_nonneg (hs_nonneg _) (hs_nonneg _)
        · exact hs_le_opNorm hN _
        · exact hs_le_opNorm hN _
        · exact hs_le_opNorm hN _
    _ = (‖A - 1‖ + ‖B - 1‖) * ‖A - B‖ / 2 := by ring

/-- **The change of the gauge action between two axial references** (Supplement, the cancellation
before `eq:gauge-exp-change`).  Let the transport `T(u, w)` be holomorphic on
`ball o (R + r) ×ˢ ball 0 s`, within `M` of the identity, with `T(x, 0) = T(y, 0) = 1` at two
references `x, y` of the closed ball of the radius `R`.  If `T(x, z)` and `T(y, z)` are unitary,
the gauge actions at them differ by at most `(2M² / (r s²)) ‖z‖² ‖y - x‖`. -/
theorem abs_gaugeAction_sub_le_of_transport [NeZero N] {E P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup P] [NormedSpace ℂ P] {T : E × P → Mat} {o x y : E}
    {z : P} {R r s M : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hT : DifferentiableOn ℂ T (ball o (R + r) ×ˢ ball 0 s))
    (hM : ∀ u ∈ ball o (R + r) ×ˢ ball (0 : P) s, ‖T u - 1‖ ≤ M)
    (hx : x ∈ closedBall o R) (hy : y ∈ closedBall o R) (hz : z ∈ ball (0 : P) s)
    (hx₀ : T (x, 0) = 1) (hy₀ : T (y, 0) = 1) (hxz : T (x, z) ∈ unitaryGroup (Fin N) ℂ)
    (hyz : T (y, z) ∈ unitaryGroup (Fin N) ℂ) :
    |(1 - (ntr (T (y, z))).re) - (1 - (ntr (T (x, z))).re)| ≤
      2 * M ^ 2 / (r * s ^ 2) * ‖z‖ ^ 2 * ‖y - x‖ := by
  have hball : closedBall o R ⊆ ball o (R + r) := closedBall_subset_ball (by linarith)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM (x, 0) ⟨hball hx, mem_ball_self hs⟩)
  -- the lemma of Schwarz in the second variable bounds the size of each transport
  have size : ∀ u ∈ closedBall o R, T (u, 0) = 1 → ‖T (u, z) - 1‖ ≤ M / s * ‖z‖ := by
    intro u hu hu₀
    have hu' := hball hu
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun w ↦ T (u, w)) (c := 0)
      (hT.comp ((differentiable_const u).prodMk differentiable_id).differentiableOn
        fun w hw ↦ ⟨hu', hw⟩)
      (fun w hw ↦ by
        rw [mem_closedBall, dist_eq_norm, hu₀]
        exact hM (u, w) ⟨hu', hw⟩) hz
    simpa [dist_eq_norm, hu₀] using h
  -- the mixed derivative bound gives the difference of the two transports
  have diff := Complex.norm_sub_le_of_eq_at_snd_zero hr hs hT hM hx hy hz (hx₀.trans hy₀.symm)
  calc |(1 - (ntr (T (y, z))).re) - (1 - (ntr (T (x, z))).re)|
      ≤ (‖T (y, z) - 1‖ + ‖T (x, z) - 1‖) * ‖T (y, z) - T (x, z)‖ / 2 :=
        abs_one_sub_re_ntr_sub_le hyz hxz
    _ ≤ (M / s * ‖z‖ + M / s * ‖z‖) * (2 * M / (r * s) * ‖z‖ * ‖y - x‖) / 2 := by
        gcongr
        exacts [size y hy hy₀, size x hx hx₀]
    _ = 2 * M ^ 2 / (r * s ^ 2) * ‖z‖ ^ 2 * ‖y - x‖ := by
        field_simp
        ring

end CoreLean.WilsonLoop
