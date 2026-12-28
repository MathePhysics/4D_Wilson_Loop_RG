module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The `L²` operator norm of a submatrix

For the `L²` operator norm of matrices (`Matrix.Norms.L2Operator`), a submatrix `A.submatrix f g`
along injective maps of the indices has norm at most `‖A‖`: it is `P A Qᴴ` with `P` and `Q` the
rows of the identity at `f` and `g`, which are partial isometries, `P Pᴴ = 1`.

## Main statements

* `Matrix.l2_opNorm_submatrix_one_le`: the rows of the identity matrix along an injective map
  have norm at most `1`.
* `Matrix.l2_opNorm_submatrix_le`: `‖A.submatrix f g‖ ≤ ‖A‖` for injective `f` and `g`.

## Implementation notes

Mathlib candidates, for `Mathlib/Analysis/CStarAlgebra/Matrix.lean`; Mathlib has the case of a
permutation (`Matrix.permMatrix_l2_opNorm_le`) only.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n m' n' 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [RCLike 𝕜]

/-- **The rows of the identity matrix along an injective map have norm at most `1`**: the matrix
`P = 1.submatrix f id` satisfies `P Pᴴ = 1`, so that `‖P‖² = ‖P Pᴴ‖ ≤ 1`. -/
theorem l2_opNorm_submatrix_one_le [DecidableEq m] {f : m' → m} (hf : Function.Injective f) :
    ‖(1 : Matrix m m 𝕜).submatrix f id‖ ≤ 1 := by
  classical
  set P := (1 : Matrix m m 𝕜).submatrix f id
  have h : P * Pᴴ = 1 := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff]
  have h1 : ‖(1 : Matrix m' m' 𝕜)‖ ≤ 1 := by
    rw [l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have h2 : ‖P‖ * ‖P‖ ≤ 1 := by
    rwa [← l2_opNorm_conjTranspose P, ← l2_opNorm_conjTranspose_mul_self,
      conjTranspose_conjTranspose, h]
  nlinarith [norm_nonneg P]

/-- **A submatrix along injective maps of the indices has a smaller `L²` operator norm**:
`‖A.submatrix f g‖ ≤ ‖A‖`, since `A.submatrix f g = P A Qᴴ` with `P`, `Q` the rows of the
identity at `f` and `g` (`l2_opNorm_submatrix_one_le`). -/
theorem l2_opNorm_submatrix_le [DecidableEq n] [DecidableEq n'] (A : Matrix m n 𝕜) {f : m' → m}
    {g : n' → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  classical
  have e : A.submatrix f g =
      (1 : Matrix m m 𝕜).submatrix f id * A * ((1 : Matrix n n 𝕜).submatrix g id)ᴴ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [e]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  refine (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
  have h1 := l2_opNorm_submatrix_one_le (𝕜 := 𝕜) hf
  have h2 := l2_opNorm_submatrix_one_le (𝕜 := 𝕜) hg
  calc _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

end Matrix
