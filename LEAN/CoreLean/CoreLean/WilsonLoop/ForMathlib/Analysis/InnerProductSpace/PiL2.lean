module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The norm in the coordinates of an orthonormal basis

For an orthonormal basis `b` of a real inner product space, `‖x‖²` is the sum of the squares of
the coordinates of `x`, written as the dot product of the coordinate vector `b.toBasis.equivFun x`
with itself.  This is the form in which a Euclidean norm enters the statements on Gaussian
integrals in coordinates (`ProbabilityTheory.differentiableAt_complexGaussianIntegral`).

## Main statements

* `OrthonormalBasis.toBasis_equivFun_dotProduct_self`: `b.toBasis.equivFun x ⬝ᵥ
  b.toBasis.equivFun x = ‖x‖²`.
* `EuclideanSpace.sum_pow_four_le`: `Σ_i x_i⁴ ≤ ‖x‖⁴` in `EuclideanSpace ℝ ι`.
-/

@[expose] public section

namespace OrthonormalBasis

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **In an orthonormal basis `‖x‖²` is the dot product of the coordinates of `x` with
themselves.** -/
theorem toBasis_equivFun_dotProduct_self (b : OrthonormalBasis ι ℝ V) (x : V) :
    b.toBasis.equivFun x ⬝ᵥ b.toBasis.equivFun x = ‖x‖ ^ 2 := by
  rw [← b.sum_sq_inner_right]
  simp [dotProduct, ← sq, b.repr_apply_apply]

end OrthonormalBasis

namespace EuclideanSpace

/-- **`Σ_i x_i⁴ ≤ ‖x‖⁴`** in `EuclideanSpace ℝ ι`, since `x_i² ≤ ‖x‖²` and `Σ_i x_i² = ‖x‖²`. -/
theorem sum_pow_four_le {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ∑ i, x i ^ 4 ≤ ‖x‖ ^ 4 := by
  have h (i : ι) : x i ^ 4 ≤ ‖x‖ ^ 2 * x i ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2
    rw [Real.norm_eq_abs, sq_abs] at this
    nlinarith [sq_nonneg (x i)]
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [← Finset.mul_sum, show ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 by ring, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

end EuclideanSpace
