module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Taylor polynomials of `x ↦ e^{ix}`, and the chord `‖e^{ix} - 1‖`

For real `x`, the Taylor polynomial of order `n - 1` of `x ↦ e^{ix}` at `0` approximates it with
the error `|x|^n / n!`, for every `x`, not only near `0`:

`‖e^{ix} - Σ_{k<n} (ix)^k / k!‖ ≤ |x|^n / n!`.

Mathlib has the case `n = 1` (`Real.norm_exp_I_mul_ofReal_sub_one_le`) and, for complex `x`, bounds
with the factor `e^{‖x‖}` (`Complex.norm_exp_sub_sum_le_norm_mul_exp`), which grow with `x`.

## Main statements

* `Real.norm_exp_I_mul_ofReal_sub_sum_le`: the bound above.
* `Real.norm_exp_I_mul_ofReal_sub_one_sub_le`, `Real.norm_exp_I_mul_ofReal_sub_quadratic_le`: the
  orders `2` and `3`, `‖e^{ix} - 1 - ix‖ ≤ x²/2` and `‖e^{ix} - (1 + ix - x²/2)‖ ≤ |x|³/6`.
* `Real.abs_two_mul_sin_half_sub_le`: `|2 sin(x/2) - x| ≤ |x|³/24`, from `|y - sin y| ≤ |y|³/6`
  (`Real.abs_sub_sin_le`).
* `Real.norm_sub_norm_pow_three_div_le_norm_exp_I_mul_ofReal_sub_one`: the chord
  `‖e^{ix} - 1‖ = |2 sin(x/2)|` is at least `‖x‖ - ‖x‖³/24`, the lower partner of Mathlib's
  `Real.norm_exp_I_mul_ofReal_sub_one_le`.

## Implementation notes

The remainder `R_n(x) = e^{ix} - Σ_{k<n} (ix)^k / k!` has `R_{n+1}' = i R_n`, `R_{n+1}(0) = 0` and
`R_n(-x) = conj R_n(x)`; the bound follows by induction on `n`, by the mean value inequality
against `x^{n+1}/(n+1)!` on `[0, x]` (`image_norm_le_of_norm_deriv_right_le_deriv_boundary'`).
-/

@[expose] public section

open Complex Finset

namespace Real

/-- The remainder `e^{ix} - Σ_{k<n} (ix)^k / k!` of the Taylor polynomial of `x ↦ e^{ix}`. -/
noncomputable def expIRemainder (n : ℕ) (x : ℝ) : ℂ :=
  cexp (I * x) - ∑ k ∈ range n, (I * x) ^ k / k.factorial

private theorem hasDerivAt_expIRemainder (n : ℕ) (x : ℝ) :
    HasDerivAt (expIRemainder (n + 1)) (I * expIRemainder n x) x := by
  induction n with
  | zero =>
    have e : expIRemainder 1 = fun y : ℝ ↦ cexp (I * y) - 1 := by
      funext y
      simp [expIRemainder]
    rw [e]
    simpa [expIRemainder, mul_comm] using
      (((hasDerivAt_id (x : ℂ)).const_mul I).cexp.comp_ofReal).sub_const 1
  | succ n ih =>
    have hp : HasDerivAt (fun y : ℝ ↦ (I * y) ^ (n + 1) / ((n + 1).factorial : ℂ))
        (I * ((I * x) ^ n / n.factorial)) x := by
      convert ((hasDerivAt_pow (n + 1) (x : ℂ)).comp_ofReal).const_mul
        (I ^ (n + 1) / ((n + 1).factorial : ℂ)) using 1
      · funext y
        ring
      · push_cast [Nat.factorial_succ]
        field_simp
        ring
    have e : expIRemainder (n + 1 + 1) = fun y ↦ expIRemainder (n + 1) y -
        (I * y) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      funext y
      simp only [expIRemainder, sum_range_succ]
      ring
    rw [e]
    convert ih.sub hp using 1
    simp only [expIRemainder, sum_range_succ]
    ring

private theorem expIRemainder_neg (n : ℕ) (x : ℝ) :
    expIRemainder n (-x) = (starRingEnd ℂ) (expIRemainder n x) := by
  simp only [expIRemainder, map_sub, map_sum, map_div₀, map_pow, map_mul, conj_I, conj_ofReal,
    map_natCast, ← exp_conj, ofReal_neg]
  congr 1
  · congr 1
    ring
  · refine sum_congr rfl fun k _ ↦ ?_
    congr 2
    ring

/-- **The Taylor polynomials of `x ↦ e^{ix}`**: for real `x`,
`‖e^{ix} - Σ_{k<n} (ix)^k / k!‖ ≤ |x|^n / n!`. -/
theorem norm_exp_I_mul_ofReal_sub_sum_le (n : ℕ) (x : ℝ) :
    ‖cexp (I * x) - ∑ k ∈ range n, (I * x) ^ k / k.factorial‖ ≤ |x| ^ n / n.factorial := by
  change ‖expIRemainder n x‖ ≤ _
  induction n generalizing x with
  | zero => simp [expIRemainder, norm_exp_I_mul_ofReal]
  | succ n ih =>
    wlog hx : 0 ≤ x generalizing x
    · simpa [expIRemainder_neg] using this (-x) (by linarith)
    rw [abs_of_nonneg hx]
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := expIRemainder (n + 1)) (B := fun t ↦ t ^ (n + 1) / (n + 1).factorial)
      (B' := fun t ↦ t ^ n / n.factorial)
      (fun t _ ↦ (hasDerivAt_expIRemainder n t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_expIRemainder n t).hasDerivWithinAt)
      (by simp [expIRemainder, sum_range_succ']) (by fun_prop) (fun t _ ↦ ?_) (fun t ht ↦ ?_)
      ⟨hx, le_rfl⟩
    · convert ((hasDerivAt_pow (n + 1) t).div_const ((n + 1).factorial : ℝ)).hasDerivWithinAt
        (s := Set.Ici t) using 1
      push_cast [Nat.factorial_succ]
      field_simp
    · rw [norm_mul, norm_I, one_mul]
      simpa [abs_of_nonneg ht.1] using ih t

/-- **The first-order Taylor polynomial of `x ↦ e^{ix}`**: `‖e^{ix} - 1 - ix‖ ≤ x² / 2` for real
`x`. -/
theorem norm_exp_I_mul_ofReal_sub_one_sub_le (x : ℝ) :
    ‖cexp (I * x) - 1 - I * x‖ ≤ x ^ 2 / 2 := by
  have h := norm_exp_I_mul_ofReal_sub_sum_le 2 x
  rw [sq_abs] at h
  simpa [sum_range_succ, sub_sub] using h

/-- **The second-order Taylor polynomial of `x ↦ e^{ix}`**:
`‖e^{ix} - (1 + ix - x²/2)‖ ≤ |x|³ / 6` for real `x`. -/
theorem norm_exp_I_mul_ofReal_sub_quadratic_le (x : ℝ) :
    ‖cexp (I * x) - (1 + I * x - x ^ 2 / 2)‖ ≤ |x| ^ 3 / 6 := by
  have h := norm_exp_I_mul_ofReal_sub_sum_le 3 x
  have e : ∑ k ∈ range 3, (I * x) ^ k / (k.factorial : ℂ) = 1 + I * x - x ^ 2 / 2 := by
    simp [sum_range_succ, mul_pow, Nat.factorial]
    ring
  rwa [e, show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at h

/-- **`2 sin(x/2)` is `x` up to `|x|³/24`**, for every real `x`; the constant `1/24` is that of
the Taylor expansion `2 sin(x/2) = x - x³/24 + O(x⁵)`. -/
theorem abs_two_mul_sin_half_sub_le (x : ℝ) : |2 * sin (x / 2) - x| ≤ |x| ^ 3 / 24 := by
  have h := abs_sub_sin_le (x / 2)
  rw [abs_sub_comm, abs_div, abs_two] at h
  rw [show 2 * sin (x / 2) - x = 2 * (sin (x / 2) - x / 2) by ring, abs_mul, abs_two]
  calc 2 * |sin (x / 2) - x / 2| ≤ 2 * ((|x| / 2) ^ 3 / 6) := by gcongr
    _ = |x| ^ 3 / 24 := by ring

/-- **The chord `‖e^{ix} - 1‖` is at least `‖x‖ - ‖x‖³/24`**, for every real `x`. -/
theorem norm_sub_norm_pow_three_div_le_norm_exp_I_mul_ofReal_sub_one (x : ℝ) :
    ‖x‖ - ‖x‖ ^ 3 / 24 ≤ ‖cexp (I * x) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub x (2 * sin (x / 2)), abs_sub_comm x (2 * sin (x / 2)),
    abs_two_mul_sin_half_sub_le x, abs_mul (2 : ℝ) (sin (x / 2)), abs_two (α := ℝ)]

end Real
