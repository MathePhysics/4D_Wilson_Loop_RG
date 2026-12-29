module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The sum of the squares of the distances to a point

For a finite family `v` of vectors of a real inner product space and a point `w`,
`Σ_i ‖v i - w‖² = Σ_i ‖v i‖² - 2 ⟪Σ_i v i, w⟫ + n ‖w‖²`, with `n` the number of terms; if the
family has the sum `0`, the cross term vanishes (the parallel axis theorem).  This is the form in
which the gauge fixing of a block, `x ↦ λ(x) - λ(y)`, is read on the gauge parameters with mean
zero on the block (`WilsonLoop.norm_unitGaugeFixingMap_oneC_covariantDerivative_sq`).

## Main statements

* `Finset.sum_norm_sub_sq_real`: `Σ_i ‖v i - w‖² = Σ_i ‖v i‖² - 2 ⟪Σ_i v i, w⟫ + n ‖w‖²`.
* `Finset.sum_norm_sub_sq_of_sum_eq_zero`: `Σ_i ‖v i - w‖² = Σ_i ‖v i‖² + n ‖w‖²` if `Σ_i v i = 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Finset

variable {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The sum of the squares of the distances of a finite family to a point**:
`Σ_i ‖v i - w‖² = Σ_i ‖v i‖² - 2 ⟪Σ_i v i, w⟫ + n ‖w‖²`, `n` the number of terms. -/
theorem sum_norm_sub_sq_real (s : Finset ι) (v : ι → E) (w : E) :
    ∑ i ∈ s, ‖v i - w‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 - 2 * ⟪∑ i ∈ s, v i, w⟫ + #s * ‖w‖ ^ 2 := by
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_inner, ← mul_sum, sum_const,
    nsmul_eq_mul]

/-- **The parallel axis theorem**: for a finite family with the sum `0`,
`Σ_i ‖v i - w‖² = Σ_i ‖v i‖² + n ‖w‖²`, `n` the number of terms. -/
theorem sum_norm_sub_sq_of_sum_eq_zero {s : Finset ι} {v : ι → E} (hv : ∑ i ∈ s, v i = 0)
    (w : E) : ∑ i ∈ s, ‖v i - w‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 + #s * ‖w‖ ^ 2 := by
  rw [sum_norm_sub_sq_real, hv, inner_zero_left, mul_zero, sub_zero]

end Finset
