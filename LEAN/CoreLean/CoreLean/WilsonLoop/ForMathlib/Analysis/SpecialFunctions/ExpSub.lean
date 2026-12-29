module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differences of exponentials, relative to the exponentials

## Main statements

* `Real.abs_exp_sub_exp_le`: `|e^x - e^y| ≤ |x - y| (e^x + e^y)`.
* `Real.abs_exp_sub_exp_le_of_abs_sub_le`: `|e^y - e^x| ≤ (e^D - 1) e^x` for `|y - x| ≤ D`.
* `Complex.norm_exp_sub_exp_le_mul_max`: `|e^z - e^w| ≤ |z - w| max(e^{Re z}, e^{Re w})`.
* `Complex.norm_exp_sub_exp_le`: `|e^z - e^w| ≤ |z - w| (e^{Re z} + e^{Re w})`, the complex form of
  the first statement.

## Implementation notes

* `Real.abs_exp_sub_exp_le` compares the exponential weights of two real exponents in [WL]
  `thm:lf-comparison`.  It uses the tangent bound at each endpoint.
* The other statements are used in the comparison of two integrals in the Supplement
  (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`): the second in the proof of
  `lem:quantitative-tools`(ii), the complex ones, which integrate the derivative of the exponential
  on the segment, in the proof of `eq:common-integral`.
* Upstream's `CoreLean.norm_exp_sub_exp_le` uses a common bound on the norms of the exponents in a
  normed algebra, which can be large even when both real weights are small.

Mathlib candidates, for `Mathlib/Analysis/Complex/Exponential.lean` (the real statements) and
`Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean` (the complex ones).
-/

@[expose] public section

namespace Real

/-- The difference of two exponentials relative to their sum is at most the difference
of the exponents in absolute value ([WL] proof of `thm:lf-comparison`). -/
theorem abs_exp_sub_exp_le (x y : ℝ) : |exp x - exp y| ≤ |x - y| * (exp x + exp y) := by
  have bound (a b : ℝ) : exp a - exp b ≤ |a - b| * (exp a + exp b) := by
    have h := add_one_le_exp (b - a)
    rw [exp_sub, le_div_iff₀ (exp_pos a)] at h
    calc
      exp a - exp b ≤ (a - b) * exp a := by linarith
      _ ≤ |a - b| * (exp a + exp b) :=
        mul_le_mul (le_abs_self _) (le_add_of_nonneg_right (exp_pos _).le)
          (exp_pos _).le (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨bound x y, by rw [abs_sub_comm, add_comm]; exact bound y x⟩

/-- `|e^y - e^x| ≤ (e^D - 1) e^x` for real `x, y` with `|y - x| ≤ D` (Supplement, the proof of
`lem:quantitative-tools`(ii)). -/
theorem abs_exp_sub_exp_le_of_abs_sub_le {x y D : ℝ} (h : |y - x| ≤ D) :
    |exp y - exp x| ≤ (exp D - 1) * exp x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have hy : exp y = exp (y - x) * exp x := by rw [← exp_add, sub_add_cancel]
  have hle : exp (y - x) ≤ exp D := exp_le_exp.2 h₂
  -- `2 ≤ e^t + e^{-t}` for `t = y - x`
  have hge : 2 - exp D ≤ exp (y - x) := by
    have : exp (-(y - x)) ≤ exp D := exp_le_exp.2 (by linarith)
    linarith [add_one_le_exp (y - x), add_one_le_exp (-(y - x))]
  rw [hy, ← sub_one_mul, abs_mul, abs_exp]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Real

namespace Complex

/-- **The difference of two complex exponentials**:
`|e^z - e^w| ≤ |z - w| max(e^{Re z}, e^{Re w})`, the mean value inequality on the half-plane
`Re u ≤ max(Re z, Re w)`. -/
theorem norm_exp_sub_exp_le_mul_max (z w : ℂ) :
    ‖exp z - exp w‖ ≤ ‖z - w‖ * max (Real.exp z.re) (Real.exp w.re) := by
  rw [← Real.exp_monotone.map_max, mul_comm]
  exact (convex_halfSpace_re_le (max z.re w.re)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ differentiableAt_exp)
    (fun u hu ↦ by rw [deriv_exp, norm_exp]; exact Real.exp_le_exp.2 hu)
    (le_max_right z.re w.re) (le_max_left z.re w.re)

/-- The difference of two complex exponentials is at most the difference of the exponents times the
sum of the absolute values: `|e^z - e^w| ≤ |z - w| (e^{Re z} + e^{Re w})` (Supplement, the proof of
`eq:common-integral`). -/
theorem norm_exp_sub_exp_le (z w : ℂ) :
    ‖exp z - exp w‖ ≤ ‖z - w‖ * (Real.exp z.re + Real.exp w.re) :=
  (norm_exp_sub_exp_le_mul_max z w).trans <| mul_le_mul_of_nonneg_left
    (max_le_add_of_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _)

end Complex
