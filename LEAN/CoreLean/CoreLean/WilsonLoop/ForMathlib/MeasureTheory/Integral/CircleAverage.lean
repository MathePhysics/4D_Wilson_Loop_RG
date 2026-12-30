module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.Bounds
public import Mathlib.Analysis.Complex.MeanValue

/-!
# Means and integrals over circles

## Main statements

* `Seminorm.circleAverage_le`: a continuous seminorm of a circle average is at most the bound of the
  seminorm on the circle.
* `Real.circleAverage_zpow_smul`: the mean of `z ^ n` over the unit circle is zero for `n ≠ 0`.
* `Real.circleAverage_eq_of_differentiableOn_annulus`: the mean of a function which is holomorphic
  near a closed annulus is the same over its two boundary circles.
* `ContinuousLinearMap.circleIntegral_comp_comm`: a continuous linear map commutes with an integral
  over a circle.

## Implementation notes

In Mathlib the statements would stand in `Mathlib/MeasureTheory/Integral/CircleAverage.lean`, beside
`ContinuousLinearMap.circleAverage_comp_comm`, and the one on annuli in
`Mathlib/Analysis/Complex/MeanValue.lean`.

## References

Supplement, "Choice of radii": the coefficients of the Chebyshev expansion, "by moving the circle".
-/

@[expose] public section

open Complex Metric Set

open scoped Real

variable {E : Type*} [NormedAddCommGroup E]

/-- **A continuous seminorm of a circle average** is at most the bound of the seminorm on the
circle. -/
theorem Seminorm.circleAverage_le [NormedSpace ℝ E] [CompleteSpace E] {p : Seminorm ℝ E}
    (hp : Continuous p) {f : ℂ → E} {c : ℂ} {R C : ℝ} (h : ∀ z ∈ sphere c |R|, p (f z) ≤ C) :
    p (Real.circleAverage f c R) ≤ C := by
  have hπ := Real.two_pi_pos
  have hle : p (∫ θ in 0..2 * π, f (circleMap c R θ)) ≤ C * (2 * π) := by
    rw [intervalIntegral.integral_of_le hπ.le]
    refine (p.apply_integral_le hp _).trans ((le_abs_self _).trans ?_)
    have := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := MeasureTheory.volume) (s := Ioc 0 (2 * π)) (f := fun θ ↦ p (f (circleMap c R θ)))
      (C := C) measure_Ioc_lt_top fun θ _ ↦ by
        rw [Real.norm_of_nonneg (apply_nonneg p _)]
        exact h _ (circleMap_mem_sphere' c R θ)
    simpa [Real.pi_pos.le] using this
  rw [Real.circleAverage_def, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hπ]
  linarith

/-- The mean of `z ^ n` over the unit circle is zero for `n ≠ 0`. -/
theorem Real.circleAverage_zpow_smul [NormedSpace ℂ E] [CompleteSpace E] (n : ℤ) (w : E) :
    Real.circleAverage (fun z ↦ z ^ n • w) 0 1 = if n = 0 then w else 0 := by
  split_ifs with hn
  · simp [hn, Real.circleAverage_const]
  · have h : (∮ z in C(0, 1), z ^ (n - 1)) = 0 := by
      simpa using circleIntegral.integral_sub_zpow_of_ne (n := n - 1) (by omega) 0 0 1
    have h' : (∮ z in C(0, 1), (z - 0)⁻¹ • z ^ n • w) = ∮ z in C(0, 1), z ^ (n - 1) • w :=
      circleIntegral.integral_congr zero_le_one fun z hz ↦ by
        have hz0 : z ≠ 0 := by
          rintro rfl
          simp at hz
        simp only [sub_zero, smul_smul, zpow_sub_one₀ hz0, mul_comm]
    rw [Real.circleAverage_eq_circleIntegral one_ne_zero, h', circleIntegral.integral_smul_const, h,
      zero_smul, smul_zero]

/-- **Moving the circle**: the mean of a function which is holomorphic near a closed annulus is the
same over its two boundary circles. -/
theorem Real.circleAverage_eq_of_differentiableOn_annulus [NormedSpace ℂ E] {f : ℂ → E} {c : ℂ}
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hf : ∀ z, r ≤ ‖z - c‖ → ‖z - c‖ ≤ R → DifferentiableAt ℂ f z) :
    Real.circleAverage f c R = Real.circleAverage f c r := by
  rw [Real.circleAverage_eq_circleIntegral (hr.trans_le hrR).ne',
    Real.circleAverage_eq_circleIntegral hr.ne',
    circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable hr hrR
      countable_empty (fun z hz ↦ (hf z (by simpa [dist_eq_norm] using hz.2)
        (by simpa [dist_eq_norm] using hz.1)).continuousAt.continuousWithinAt)
      fun z hz ↦ hf z (by simpa [dist_eq_norm] using (not_le.1 (mt mem_closedBall.2 hz.1.2)).le)
        (by simpa [dist_eq_norm] using (mem_ball.1 hz.1.1).le)]

/-- A continuous linear map commutes with an integral over a circle. -/
theorem ContinuousLinearMap.circleIntegral_comp_comm {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [NormedSpace ℂ E] [CompleteSpace E] [CompleteSpace W]
    (L : W →L[ℂ] E) {f : ℂ → W} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    (∮ z in C(c, R), L (f z)) = L (∮ z in C(c, R), f z) := by
  simp only [circleIntegral, ← map_smul]
  exact L.intervalIntegral_comp_comm hf.out
