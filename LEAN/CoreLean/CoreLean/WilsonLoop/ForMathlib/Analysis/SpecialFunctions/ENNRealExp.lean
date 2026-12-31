module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Real

/-!
# Products of real exponentials in `ℝ≥0∞`

`ENNReal.ofReal_exp_add` and `ENNReal.ofReal_exp_sum` express the exponential of a sum as a
product without requiring nonnegativity of the summands. They apply to the factors in
[WL] `eq:term-majorant`.
-/

@[expose] public section

namespace ENNReal

/-- The real exponential of a sum, viewed in `ℝ≥0∞`, is a product. -/
theorem ofReal_exp_add (x y : ℝ) :
    ENNReal.ofReal (Real.exp (x + y)) =
      ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The real exponential of a finite sum, viewed in `ℝ≥0∞`, is a finite product. -/
theorem ofReal_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i ∈ s, f i)) = ∏ i ∈ s, ENNReal.ofReal (Real.exp (f i)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]

end ENNReal
