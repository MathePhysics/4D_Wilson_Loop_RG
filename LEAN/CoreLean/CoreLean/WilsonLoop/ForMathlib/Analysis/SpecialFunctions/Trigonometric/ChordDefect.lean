module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The defect of the chord: `x² - ‖e^{ix} - 1‖²`

The squared chord `‖e^{ix} - 1‖² = 4 sin²(x/2) = 2 - 2 cos x` is `x²` up to the defect
`chordDefect x = x² - (2 - 2 cos x) = O(x⁴)`.  This file bounds the defect, its first difference
and its central second difference, and bounds the chord below on `|x| ≤ 4π/3`.

## Main definitions

* `Real.chordDefect x = x² - (2 - 2 cos x)`, which is `x² - ‖e^{ix} - 1‖²`
  (`Real.chordDefect_eq`).

## Main statements

* `Complex.norm_exp_I_mul_ofReal_sub_one_sq`: `‖e^{ix} - 1‖² = 2 - 2 cos x`.
* `Real.abs_cos_sub_one_add_sq_div_two_le`: `|cos x - (1 - x²/2)| ≤ x⁴/24` for every real `x`
  (Mathlib's `Real.cos_bound` has `|x| ≤ 1` and the constant `5/96`).
* `Real.one_sub_cos_le_sq_div_two`, `Real.abs_cos_sub_one_le`: `1 - cos x ≤ x²/2`, and
  `|cos x - 1| ≤ x²/2`.
* `Real.abs_chordDefect_le`: `|chordDefect x| ≤ x⁴/12`.
* `Real.abs_chordDefect_add_sub_le`, `Real.abs_chordDefect_add_add_sub_le`: the first difference
  of the defect is at most `|y| (|x| + |y|)³`, the central second difference at most
  `y⁴/6 + x² y²`.
* `Real.sq_div_pi_sq_le_norm_exp_I_mul_ofReal_sub_one_sq`: `x²/π² ≤ ‖e^{ix} - 1‖²` for
  `|x| ≤ 4π/3`; for `|x| ≤ π` Jordan's inequality gives the constant `4/π²`.

## References

* Balaban supplement, proof of `lem:infrared`, "A calculus of second differences": "From
  `cos(ℓ ± ξ) = cos ℓ cos ξ ∓ sin ℓ sin ξ`, `|x - sin x| ≤ 2|x|³`, and `|2 - 2cos y - y²| ≤ 5y⁴`
  one obtains ... `r_s(ℓ + ξ) ∈ DC(4)`", and "`s(p) ≥ (36/25π²)|p|²` when all `|p_μ| ≤ 5π/4`".
-/

@[expose] public section

open Complex

/-- The squared chord: `‖e^{ix} - 1‖² = 2 - 2 cos x`. -/
theorem Complex.norm_exp_I_mul_ofReal_sub_one_sq (x : ℝ) :
    ‖cexp (I * x) - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two, mul_pow, Real.norm_eq_abs,
    sq_abs]
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

namespace Real

/-- **The defect of the chord**: `x² - (2 - 2 cos x)`, which is `x² - ‖e^{ix} - 1‖²`
(`chordDefect_eq`), the defect of the squared chord from the square of the arc. -/
noncomputable def chordDefect (x : ℝ) : ℝ := x ^ 2 - (2 - 2 * cos x)

theorem chordDefect_eq (x : ℝ) : chordDefect x = x ^ 2 - ‖cexp (I * x) - 1‖ ^ 2 := by
  rw [chordDefect, Complex.norm_exp_I_mul_ofReal_sub_one_sq]

@[simp]
theorem chordDefect_zero : chordDefect 0 = 0 := by simp [chordDefect]

@[simp]
theorem chordDefect_neg (x : ℝ) : chordDefect (-x) = chordDefect x := by simp [chordDefect]

/-- `|cos x - (1 - x²/2)| ≤ x⁴/24` for every real `x`. -/
theorem abs_cos_sub_one_add_sq_div_two_le (x : ℝ) : |cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  have h := norm_exp_I_mul_ofReal_sub_sum_le 4 x
  have e : (cexp (I * x) - ∑ k ∈ Finset.range 4, (I * x) ^ k / (k.factorial : ℂ)).re =
      cos x - (1 - x ^ 2 / 2) := by
    have hexp : (cexp (I * x)).re = cos x := by rw [mul_comm, exp_ofReal_mul_I_re]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_re, add_re, hexp]
    norm_num [Nat.factorial, mul_pow, pow_succ, ← ofReal_mul, div_re]
    ring
  rw [← e]
  refine (abs_re_le_norm _).trans (h.trans_eq ?_)
  rw [show |x| ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
  norm_num [Nat.factorial]

/-- **The defect of the chord is of order four**: `|chordDefect x| ≤ x⁴/12`. -/
theorem abs_chordDefect_le (x : ℝ) : |chordDefect x| ≤ x ^ 4 / 12 := by
  rw [chordDefect, show x ^ 2 - (2 - 2 * cos x) = 2 * (cos x - (1 - x ^ 2 / 2)) by ring, abs_mul,
    abs_two]
  linarith [abs_cos_sub_one_add_sq_div_two_le x]

/-- `1 - cos x ≤ x²/2`. -/
theorem one_sub_cos_le_sq_div_two (x : ℝ) : 1 - cos x ≤ x ^ 2 / 2 := by
  linarith [one_sub_sq_div_two_le_cos (x := x)]

/-- `|cos x - 1| ≤ x²/2`. -/
theorem abs_cos_sub_one_le (x : ℝ) : |cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonpos (sub_nonpos.2 (cos_le_one x))]
  linarith [one_sub_cos_le_sq_div_two x]

/-- **The first difference of the defect of the chord**:
`|chordDefect (x + y) - chordDefect x| ≤ |y| (|x| + |y|)³`. -/
theorem abs_chordDefect_add_sub_le (x y : ℝ) :
    |chordDefect (x + y) - chordDefect x| ≤ |y| * (|x| + |y|) ^ 3 := by
  have hx₀ := sub_nonneg.2 (cos_le_one x)
  have hy₀ := sub_nonneg.2 (cos_le_one y)
  rw [chordDefect, chordDefect,
    show (x + y) ^ 2 - (2 - 2 * cos (x + y)) - (x ^ 2 - (2 - 2 * cos x)) =
      2 * (cos y - (1 - y ^ 2 / 2)) + 2 * ((1 - cos y) * (1 - cos x)) + 2 * ((x - sin x) * y) +
        2 * (sin x * (y - sin y)) by rw [cos_add]; ring]
  have h₁ := abs_cos_sub_one_add_sq_div_two_le y
  have h₂ : |(1 - cos y) * (1 - cos x)| ≤ y ^ 2 / 2 * (x ^ 2 / 2) := by
    rw [abs_mul, abs_of_nonneg hy₀, abs_of_nonneg hx₀]
    exact mul_le_mul (one_sub_cos_le_sq_div_two y) (one_sub_cos_le_sq_div_two x) hx₀
      (by positivity)
  have h₃ : |(x - sin x) * y| ≤ |x| ^ 3 / 6 * |y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub_sin_le x) (abs_nonneg y)
  have h₄ : |sin x * (y - sin y)| ≤ |x| * (|y| ^ 3 / 6) := by
    rw [abs_mul]
    exact mul_le_mul abs_sin_le_abs (abs_sub_sin_le y) (abs_nonneg _) (abs_nonneg x)
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
  simp only [abs_mul (2 : ℝ), abs_two]
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hy4 : y ^ 4 = |y| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [hx2, hy2] at h₂
  rw [hy4] at h₁
  nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hx) hy, mul_nonneg (mul_nonneg hy hy) hx,
    pow_nonneg hy 4, pow_nonneg hy 3, mul_nonneg (pow_nonneg hx 3) hy,
    mul_nonneg (pow_nonneg hy 3) hx, mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 2)]

/-- **The central second difference of the defect of the chord**:
`|chordDefect (x + y) + chordDefect (x - y) - 2 chordDefect x| ≤ y⁴/6 + x² y²`. -/
theorem abs_chordDefect_add_add_sub_le (x y : ℝ) :
    |chordDefect (x + y) + chordDefect (x - y) - 2 * chordDefect x| ≤
      y ^ 4 / 6 + x ^ 2 * y ^ 2 := by
  have hx₀ := sub_nonneg.2 (cos_le_one x)
  have hy₀ := sub_nonneg.2 (cos_le_one y)
  rw [chordDefect, chordDefect, chordDefect,
    show (x + y) ^ 2 - (2 - 2 * cos (x + y)) + ((x - y) ^ 2 - (2 - 2 * cos (x - y))) -
      2 * (x ^ 2 - (2 - 2 * cos x)) =
      4 * (cos y - (1 - y ^ 2 / 2)) + 4 * ((1 - cos x) * (1 - cos y)) by
    rw [cos_add, cos_sub]; ring]
  have h₁ := abs_cos_sub_one_add_sq_div_two_le y
  have h₂ : |(1 - cos x) * (1 - cos y)| ≤ x ^ 2 / 2 * (y ^ 2 / 2) := by
    rw [abs_mul, abs_of_nonneg hy₀, abs_of_nonneg hx₀]
    exact mul_le_mul (one_sub_cos_le_sq_div_two x) (one_sub_cos_le_sq_div_two y) hy₀
      (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
  linarith

/-- **A lower bound of the chord beyond `π`**: `x²/π² ≤ ‖e^{ix} - 1‖²` for `|x| ≤ 4π/3`.  For
`|x| ≤ π` Jordan's inequality gives `4x²/π²`. -/
theorem sq_div_pi_sq_le_norm_exp_I_mul_ofReal_sub_one_sq {x : ℝ} (hx : |x| ≤ 4 * π / 3) :
    x ^ 2 / π ^ 2 ≤ ‖cexp (I * x) - 1‖ ^ 2 := by
  have hπ := pi_pos
  -- with `z = |x|/4 ∈ [0, π/3]`: `sin(2z) = 2 sin z cos z ≥ 2 (2z/π) (1/2)`
  set z := |x| / 4
  have hz₀ : 0 ≤ z := by positivity
  have hz : z ≤ π / 3 := by simp only [z]; linarith
  have hsin : 2 / π * z ≤ sin z := mul_le_sin hz₀ (by linarith)
  have hcos : 1 / 2 ≤ cos z := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hz₀ (by linarith) hz
  have hsin₀ : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz₀ (by linarith)
  have h2 : 2 * z / π ≤ sin (2 * z) := by
    rw [sin_two_mul]
    have : 2 / π * z * 1 ≤ 2 * sin z * cos z := by
      have := mul_le_mul hsin hcos (by norm_num) hsin₀
      nlinarith
    calc 2 * z / π = 2 / π * z * 1 := by ring
      _ ≤ _ := this
  have h2₀ : 0 ≤ 2 * z / π := by positivity
  rw [Complex.norm_exp_I_mul_ofReal_sub_one_sq, ← cos_abs x,
    show |x| = 2 * (2 * z) by simp only [z]; ring, cos_two_mul',
    show x ^ 2 = (2 * (2 * z)) ^ 2 by simp only [z]; rw [← sq_abs x]; ring]
  have hsq := pow_le_pow_left₀ h2₀ h2 2
  have hcs := sin_sq_add_cos_sq (2 * z)
  have : (2 * (2 * z)) ^ 2 / π ^ 2 = 4 * (2 * z / π) ^ 2 := by ring
  rw [this]
  nlinarith

end Real
