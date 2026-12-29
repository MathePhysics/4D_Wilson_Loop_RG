module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The forms of a matrix are bounded by its `L²` operator norm

For the `L²` operator norm of matrices (`Matrix.Norms.L2Operator`), the sesquilinear form
`x^* A y = star x ⬝ᵥ A y` and the bilinear form `x ⬝ᵥ A y` (without complex conjugation) of a
matrix are bounded by `‖A‖ ‖x‖₂ ‖y‖₂`: the inequality of Cauchy–Schwarz and Mathlib's
`Matrix.l2_opNorm_mulVec`.

## Main statements

* `EuclideanSpace.norm_toLp_star`: `‖star x‖₂ = ‖x‖₂`.
* `Matrix.norm_dotProduct_le`: the inequality of Cauchy–Schwarz for the dot product,
  `‖x ⬝ᵥ y‖ ≤ ‖x‖₂ ‖y‖₂`.
* `Matrix.norm_star_dotProduct_mulVec_le`: `‖x^* A y‖ ≤ ‖A‖ ‖x‖₂ ‖y‖₂`.
* `Matrix.norm_dotProduct_mulVec_le`: `‖x ⬝ᵥ A y‖ ≤ ‖A‖ ‖x‖₂ ‖y‖₂`.

## Implementation notes

Mathlib candidates, for `Mathlib/Analysis/CStarAlgebra/Matrix.lean` next to
`Matrix.l2_opNorm_mulVec` (and `Mathlib/Analysis/InnerProductSpace/PiL2.lean` for the first two).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

namespace EuclideanSpace

/-- The conjugate of a vector has the same `L²` norm: `‖star x‖₂ = ‖x‖₂`. -/
theorem norm_toLp_star (x : n → 𝕜) : ‖WithLp.toLp 2 (star x)‖ = ‖WithLp.toLp 2 x‖ := by
  simp only [EuclideanSpace.norm_eq, Pi.star_apply, norm_star]

end EuclideanSpace

namespace Matrix

/-- **The sesquilinear form `x^* y` is the inner product of `ℓ²`**: `star x ⬝ᵥ y = ⟪x, y⟫`. -/
theorem star_dotProduct_eq_inner (x y : n → 𝕜) :
    star x ⬝ᵥ y = inner 𝕜 (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

/-- **The inequality of Cauchy–Schwarz for the dot product**: `‖x ⬝ᵥ y‖ ≤ ‖x‖₂ ‖y‖₂`. -/
theorem norm_dotProduct_le (x y : n → 𝕜) :
    ‖x ⬝ᵥ y‖ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  rw [← star_star x, star_dotProduct_eq_inner, EuclideanSpace.norm_toLp_star]
  exact norm_inner_le_norm _ _

variable [DecidableEq n]

/-- **The sesquilinear form of a matrix is bounded by its `L²` operator norm**:
`‖x^* A y‖ ≤ ‖A‖ ‖x‖₂ ‖y‖₂`. -/
theorem norm_star_dotProduct_mulVec_le (A : Matrix m n 𝕜) (x : m → 𝕜) (y : n → 𝕜) :
    ‖star x ⬝ᵥ (A *ᵥ y)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  calc ‖star x ⬝ᵥ (A *ᵥ y)‖ = ‖inner 𝕜 (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ y))‖ := by
        rw [star_dotProduct_eq_inner]
    _ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (A *ᵥ y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 x‖ * (‖A‖ * ‖WithLp.toLp 2 y‖) := by
        gcongr
        exact l2_opNorm_mulVec A (WithLp.toLp 2 y)
    _ = ‖A‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by ring

/-- **The bilinear form of a matrix is bounded by its `L²` operator norm**:
`‖x ⬝ᵥ A y‖ ≤ ‖A‖ ‖x‖₂ ‖y‖₂`, for the bilinear form `x ⬝ᵥ A y = Σ_{ij} x_i A_{ij} y_j`
(without complex conjugation). -/
theorem norm_dotProduct_mulVec_le (A : Matrix m n 𝕜) (x : m → 𝕜) (y : n → 𝕜) :
    ‖x ⬝ᵥ (A *ᵥ y)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  simpa only [star_star, EuclideanSpace.norm_toLp_star] using
    norm_star_dotProduct_mulVec_le A (star x) y

end Matrix
