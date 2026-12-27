module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The square of the norm in the coordinates of an orthonormal basis

For an orthonormal basis `b` of a real inner product space, `‖x‖²` is the sum of the squares of
the coordinates of `x`, written as the dot product of the coordinate vector `b.toBasis.equivFun x`
with itself.  This is the form in which a Euclidean norm enters the statements on Gaussian
integrals in coordinates (`ProbabilityTheory.differentiableAt_complexGaussianIntegral`).

## Main statements

* `OrthonormalBasis.toBasis_equivFun_dotProduct_self`: `b.toBasis.equivFun x ⬝ᵥ
  b.toBasis.equivFun x = ‖x‖²`.
-/

namespace OrthonormalBasis

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **In an orthonormal basis `‖x‖²` is the dot product of the coordinates of `x` with
themselves.** -/
theorem toBasis_equivFun_dotProduct_self (b : OrthonormalBasis ι ℝ V) (x : V) :
    b.toBasis.equivFun x ⬝ᵥ b.toBasis.equivFun x = ‖x‖ ^ 2 := by
  rw [← b.sum_sq_inner_right]
  simp [dotProduct, ← sq, b.repr_apply_apply]

end OrthonormalBasis
