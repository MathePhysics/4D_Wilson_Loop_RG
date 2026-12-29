module

public import Mathlib.Analysis.Complex.Exponential

/-!
# A relative bound for differences of real exponentials

`Real.abs_exp_sub_exp_le` compares the exponential weights of two real exponents in [WL]
`thm:lf-comparison`. It uses the tangent bound at each endpoint. Upstream's
`CoreLean.norm_exp_sub_exp_le` uses a common bound on the norms of the exponents in a
normed algebra, which can be large even when both real weights are small.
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

end Real
