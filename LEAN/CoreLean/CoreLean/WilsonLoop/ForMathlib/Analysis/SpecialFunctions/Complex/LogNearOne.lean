module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The argument near one, and logarithms of positive numbers

## Main statements

* `Complex.abs_arg_le_pi_div_six_of_norm_sub_one_le`: `|arg z| ≤ π/6` for `|z - 1| ≤ 1/2`.
* `Complex.eq_neg_log_of_exp_neg_eq_ofReal`: a number `w` with `|Im w| < π/2` and `e^{-w}` real is
  the real number `-log e^{-w}`.

Mathlib candidates, for `Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean` and `Log.lean`.
-/

@[expose] public section

open scoped Real

namespace Complex

/-- The disc of radius `1/2` about `1` is seen from `0` under the angle `π/6` on both sides of the
real axis. -/
theorem abs_arg_le_pi_div_six_of_norm_sub_one_le {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    |arg z| ≤ π / 6 := by
  have hre := abs_le.1 ((abs_re_le_norm _).trans hz)
  rw [sub_re, one_re] at hre
  have hn : 0 < ‖z‖ := (by linarith : (0 : ℝ) < z.re).trans_le (re_le_norm z)
  have hsq : (z.re - 1) ^ 2 + z.im ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im] at this
    linarith
  have hsq' : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have him : |z.im / ‖z‖| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (2 * z.re - 3 / 2)]
  have hs : Real.arcsin (1 / 2) = π / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [arg_of_re_nonneg (by linarith), abs_le, ← hs, ← Real.arcsin_neg]
  exact ⟨Real.monotone_arcsin (abs_le.1 him).1, Real.monotone_arcsin (abs_le.1 him).2⟩

/-- **A logarithm with a small imaginary part of a real number is real**: if `|Im w| < π/2` and
`e^{-w} = J` is real, then `J > 0` and `w = -log J`. -/
theorem eq_neg_log_of_exp_neg_eq_ofReal {w : ℂ} {J : ℝ} (hw : |w.im| < π / 2)
    (hJ : cexp (-w) = J) : 0 < J ∧ w = (-Real.log J : ℝ) := by
  have hw' := abs_lt.1 hw
  have hpos : 0 < J := by
    rw [← ofReal_re J, ← hJ, exp_re, neg_im]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  refine ⟨hpos, ?_⟩
  rw [ofReal_neg, ofReal_log hpos.le, ← hJ, log_exp, neg_neg] <;> rw [neg_im] <;>
    linarith [Real.pi_pos]

end Complex
