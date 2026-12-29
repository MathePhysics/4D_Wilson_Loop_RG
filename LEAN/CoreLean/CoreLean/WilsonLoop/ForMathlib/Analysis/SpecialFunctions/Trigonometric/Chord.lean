module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An angle is at most `π/3` times its chord, for chords at most one

For real `x`, the chord `‖e^{ix} - 1‖ = |2 sin(x/2)|` is at most the arc `|x|`
(`Real.norm_exp_I_mul_ofReal_sub_one_le`).  Conversely, for `|x| ≤ π` with a chord at most `1`,
the arc is at most `π/3` times the chord, with equality at `x = ±π/3`, whose chord is `1`:

`|x| ≤ (π/3) ‖e^{ix} - 1‖`.

For a complex number `z` of modulus one, the argument is bounded in the same way by the
distance to `1`: `|arg z| ≤ (π/3) ‖z - 1‖` if `‖z - 1‖ ≤ 1`.  Since `π/3 < 1.05`, this is the
bound `|ω| ≤ 1.05 h` on the eigenvalue angles of [WL] `lem:near-one`.

## Main statements

* `Real.mul_sin_le_sin_mul`: `sin` lies above its chords from `0` on `[0, π]`,
  `t sin a ≤ sin (t a)` for `t ∈ [0, 1]` and `a ∈ [0, π]`; Mathlib's `Real.le_sin_mul` is the
  case `a = π/2`.
* `Real.abs_le_pi_div_three_mul_norm_exp_I_mul_ofReal_sub_one`: `|x| ≤ (π/3) ‖e^{ix} - 1‖` for
  `|x| ≤ π` and `‖e^{ix} - 1‖ ≤ 1`.
* `Complex.abs_arg_le_pi_div_three_mul_norm_sub_one`: `|arg z| ≤ (π/3) ‖z - 1‖` for `‖z‖ = 1` and
  `‖z - 1‖ ≤ 1`.

## Implementation notes

With `y = |x|/2 ∈ [0, π/2]`, the chord is `2 sin y ≤ 1`, so that `y ≤ π/6`; on `[0, π/6]` the
concave function `sin` lies above its chord, `(3/π) y ≤ sin y`.  This replaces the convexity of
`arcsin` on `[0, 1/2]` in the proof of [WL] `lem:near-one`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), proof of `lem:near-one`.
-/

@[expose] public section

open Complex Real

namespace Real

/-- **`sin` lies above its chords from `0` on `[0, π]`**: `t sin a ≤ sin (t a)` for `t ∈ [0, 1]`
and `a ∈ [0, π]`, by the concavity of `sin` on `[0, π]` (`strictConcaveOn_sin_Icc`).  Mathlib's
`Real.le_sin_mul` is the case `a = π/2`. -/
theorem mul_sin_le_sin_mul {t a : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha₀ : 0 ≤ a) (ha : a ≤ π) :
    t * sin a ≤ sin (t * a) := by
  simpa using strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ ⟨ha₀, ha⟩
    (sub_nonneg.2 ht₁) ht₀ (sub_add_cancel 1 t)

/-- On `[0, π/6]`, `sin` lies above its chord: `(3/π) y ≤ sin y`. -/
private theorem three_div_pi_mul_le_sin {y : ℝ} (hy₀ : 0 ≤ y) (hy : y ≤ π / 6) :
    3 / π * y ≤ sin y := by
  have h := mul_sin_le_sin_mul (t := y / (π / 6)) (a := π / 6) (by positivity)
    ((div_le_one (by positivity)).2 hy) (by positivity) (by linarith [pi_pos])
  rw [div_mul_cancel₀ _ (by positivity), sin_pi_div_six] at h
  convert h using 1
  field_simp
  ring

/-- **An angle is at most `π/3` times its chord, for chords at most one**:
`|x| ≤ (π/3) ‖e^{ix} - 1‖` for `|x| ≤ π` and `‖e^{ix} - 1‖ ≤ 1`, with equality at `x = ±π/3`.
The converse `‖e^{ix} - 1‖ ≤ |x|` is `Real.norm_exp_I_mul_ofReal_sub_one_le`. -/
theorem abs_le_pi_div_three_mul_norm_exp_I_mul_ofReal_sub_one {x : ℝ} (hx : |x| ≤ π)
    (h : ‖cexp (I * x) - 1‖ ≤ 1) : |x| ≤ π / 3 * ‖cexp (I * x) - 1‖ := by
  set y := |x| / 2 with hy
  have hy₀ : 0 ≤ y := by positivity
  have hyπ : y ≤ π / 2 := by linarith
  have hsin : ‖cexp (I * x) - 1‖ = 2 * sin y := by
    rw [norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two, Real.norm_eq_abs]
    congr 1
    rcases le_total 0 x with hx₀ | hx₀
    · rw [hy, abs_of_nonneg hx₀, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg hx₀]))]
    · rw [hy, abs_of_nonpos hx₀, neg_div, sin_neg, abs_of_nonpos]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [abs_of_nonpos hx₀])
  rw [hsin] at h ⊢
  have hy6 : y ≤ π / 6 := by
    have : sin y ≤ sin (π / 6) := by rw [sin_pi_div_six]; linarith
    exact strictMonoOn_sin.le_iff_le ⟨by linarith [pi_pos], hyπ⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ |>.1 this
  have := three_div_pi_mul_le_sin hy₀ hy6
  have hπ := pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
  nlinarith

end Real

namespace Complex

/-- **The argument of a complex number of modulus one is at most `π/3` times its distance to `1`**,
if that distance is at most one: `|arg z| ≤ (π/3) ‖z - 1‖`. -/
theorem abs_arg_le_pi_div_three_mul_norm_sub_one {z : ℂ} (hz : ‖z‖ = 1) (h : ‖z - 1‖ ≤ 1) :
    |arg z| ≤ π / 3 * ‖z - 1‖ := by
  have e : cexp (I * (arg z : ℝ)) = z := by
    simpa [hz, mul_comm I] using norm_mul_exp_arg_mul_I z
  have := Real.abs_le_pi_div_three_mul_norm_exp_I_mul_ofReal_sub_one (abs_arg_le_pi z)
    (by rwa [e])
  rwa [e] at this

end Complex
