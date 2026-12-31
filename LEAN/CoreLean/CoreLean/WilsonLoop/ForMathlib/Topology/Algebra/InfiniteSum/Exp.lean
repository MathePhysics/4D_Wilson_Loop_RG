module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Summability of powers times a shifted exponential

`Real.summable_pow_mul_exp_neg_mul_max_sub` gives convergence of both shell sums
in [WL] `eq:count-constants`. Shifting the index up by a natural number above
the polynomial offset reduces the comparison to `Real.summable_pow_mul_exp_neg_nat_mul`.

Mathlib candidate for `Mathlib/Analysis/SpecialFunctions/Exp.lean`.
-/

public section

/-- A polynomial times an exponential which starts decaying at `b` is summable
at every positive rate ([WL] `eq:count-constants`). -/
theorem Real.summable_pow_mul_exp_neg_mul_max_sub (n : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) {r : ℝ} (hr : 0 < r) :
    Summable fun t : ℕ ↦ ((t : ℝ) + a) ^ n * Real.exp (-(r * max ((t : ℝ) - b) 0)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge a
  have hs := ((Real.summable_pow_mul_exp_neg_nat_mul n hr).comp_injective
    (add_left_injective k)).mul_right (Real.exp (r * (b + k)))
  refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun t ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith [le_max_left ((t : ℝ) - b) 0]
