module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz

/-!
# The part of the first order of a holomorphic function of linear growth

Let `f : ℂ → E` be holomorphic on the disc `|z| < R` with `‖f z‖ ≤ C |z|` there.  Then
`‖f'(0)‖ ≤ C`, and by the lemma of Schwarz for the slope `z⁻¹ f(z)` the remainder of the first order
is at most `‖f z - z f'(0)‖ ≤ (2C/R) |z|²`.

For `z = 1` this has the size of the estimate from the Taylor series (Cauchy's bounds of the
coefficients), `C/(R - 1)`, without the condition that `R` is away from `1`.

## Main statements

* `Complex.norm_deriv_zero_le_of_norm_le_mul`: `‖f'(0)‖ ≤ C`.
* `Complex.norm_sub_smul_deriv_zero_le`: `‖f z - z f'(0)‖ ≤ (2C/R) |z|²`.

A Mathlib candidate, for `Mathlib/Analysis/Complex/Schwarz.lean`.
-/

public section

open Metric Set

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {R C : ℝ}

/-- A function with `‖f z‖ ≤ C |z|` on a disc about `0` has a derivative at `0` of at most `C`. -/
theorem norm_deriv_zero_le_of_norm_le_mul (hR : 0 < R)
    (hf : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ C * ‖z‖) :
    ‖deriv f 0‖ ≤ C := by
  have hf₀ : f 0 = 0 := by simpa using hf 0 (mem_ball_self hR)
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hf (R / 2 : ℝ) (by simp [abs_of_pos hR, hR]))
    exact nonneg_of_mul_nonneg_left h (by simp [hR.ne'])
  refine norm_deriv_le_of_lip' hC ?_
  filter_upwards [ball_mem_nhds _ hR] with z hz
  simpa [hf₀] using hf z hz

/-- **The remainder of the first order of a holomorphic function of linear growth**: if `f` is
holomorphic on `|z| < R` with `‖f z‖ ≤ C |z|` there, `‖f z - z f'(0)‖ ≤ (2C/R) |z|²`. -/
theorem norm_sub_smul_deriv_zero_le [CompleteSpace E] (hd : DifferentiableOn ℂ f (ball 0 R))
    (hf : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ C * ‖z‖) {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖f z - z • deriv f 0‖ ≤ 2 * C / R * ‖z‖ ^ 2 := by
  have hR : 0 < R := pos_of_mem_ball hz
  have hf₀ : f 0 = 0 := by simpa using hf 0 (mem_ball_self hR)
  have hD := norm_deriv_zero_le_of_norm_le_mul hR hf
  have hb : ∀ w ∈ ball (0 : ℂ) R, ‖dslope f 0 w‖ ≤ C := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw₀
    · rwa [dslope_same]
    · rw [dslope_of_ne _ hw₀, slope_def_module, sub_zero, hf₀, sub_zero, norm_smul, norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.2 hw₀), mul_comm]
      exact hf w hw
  have key := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * C)
    ((differentiableOn_dslope (ball_mem_nhds _ hR)).2 hd) (fun w hw ↦ ?_) hz
  · have e : f z - z • deriv f 0 = z • (dslope f 0 z - dslope f 0 0) := by
      rw [smul_sub, dslope_same]
      simpa [hf₀] using (sub_smul_dslope f 0 z).symm
    rw [e, norm_smul, ← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left key (norm_nonneg z)).trans_eq ?_
    rw [dist_zero_right]
    ring
  · rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb w hw, hb 0 (mem_ball_self hR)])

end Complex
