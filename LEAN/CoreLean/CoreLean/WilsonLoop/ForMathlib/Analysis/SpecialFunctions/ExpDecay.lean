module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential decay compared with a real power

`Real.exp_neg_mul_sub_le_rpow` compares exponential decay in the truncated difference
`h - j - m` with a real power of the geometric ratio `L^{j - h}`. For exponents in `[0, σ]`
the shift by `m` costs a factor `L^{mσ}`. In Supplement `eq:cut-variation` the shift is two
and the exponent is at most four, giving the factor `L⁸` in `Real.exp_neg_mul_sub_two_le_rpow`.

Mathlib candidate, next to `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`.
-/

public section

namespace Real

/-- For `L ≥ 1`, `A ≥ σ log L` and `0 ≤ s ≤ σ`, the decay after any natural shift `m`
satisfies `e^{-A (h - j - m)₊} ≤ L^{mσ} (L^{j - h})^s` without an order assumption on
`j` and `h`. This generalises the second inequality of Supplement `eq:cut-variation`. -/
theorem exp_neg_mul_sub_le_rpow {L A s σ : ℝ} (hL : 1 ≤ L)
    (hA : σ * log L ≤ A) (hs : 0 ≤ s) (hs' : s ≤ σ) (j h m : ℕ) :
    exp (-(A * (h - j - m : ℕ))) ≤ L ^ ((m : ℝ) * σ) * (L ^ ((j : ℤ) - h)) ^ s := by
  have hL₀ : 0 < L := one_pos.trans_le hL
  let t := h - j - m
  have ht : (h : ℝ) - j ≤ (t : ℝ) + m := by
    have : (h : ℤ) - j ≤ (t : ℤ) + m := by omega
    exact_mod_cast this
  have hexp : -(t * σ) ≤ m * σ + ((j : ℝ) - h) * s := by
    linarith only [mul_le_mul ht hs' hs (by positivity)]
  rw [← rpow_intCast, ← rpow_mul hL₀.le, ← rpow_add hL₀, rpow_def_of_pos hL₀, exp_le_exp]
  push_cast
  calc
    -(A * t) ≤ -(σ * log L * t) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
    _ = log L * -(t * σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (log_nonneg hL)

/-- For `L ≥ 1`, `A ≥ 4 log L` and `0 ≤ s ≤ 4`, we have
`e^{-A (h - j - 2)₊} ≤ L⁸ (L^{j - h})^s` for all natural numbers `j` and `h`.
Used with `s = 2 + D` in the second inequality of Supplement `eq:cut-variation`. -/
theorem exp_neg_mul_sub_two_le_rpow {L A s : ℝ} (hL : 1 ≤ L)
    (hA : 4 * log L ≤ A) (hs : 0 ≤ s) (hs' : s ≤ 4) (j h : ℕ) :
    exp (-(A * (h - j - 2 : ℕ))) ≤ L ^ 8 * (L ^ ((j : ℤ) - h)) ^ s := by
  rw [← rpow_natCast, show ((8 : ℕ) : ℝ) = (2 : ℕ) * (4 : ℝ) by norm_num]
  exact exp_neg_mul_sub_le_rpow hL hA hs hs' j h 2

end Real
