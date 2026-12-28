module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.HilbertSchmidt
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The `L²` operator norm of a matrix, its entries and its Frobenius norm

The matrix forms of `OrthonormalBasis.opNorm_le_sqrt_sum_norm_inner_sq` and
`OrthonormalBasis.opNorm_le_of_norm_inner_le`, for the `L²` operator norm of matrices
(`Matrix.Norms.L2Operator`): `‖A‖ ≤ √(Σ_{ij} ‖A_{ij}‖²)`, and `‖A‖ ≤ √(card m · card n) · c` when
every entry has norm at most `c`; conversely, every entry is at most `‖A‖`.

## Main statements

* `Matrix.norm_apply_le_l2_opNorm`: `‖A_{ij}‖ ≤ ‖A‖`.
* `Matrix.l2_opNorm_le_sqrt_sum_norm_apply_sq`: `‖A‖ ≤ √(Σ_{ij} ‖A_{ij}‖²)`.
* `Matrix.l2_opNorm_le_of_norm_apply_le`: `‖A_{ij}‖ ≤ c` for all `i, j` gives
  `‖A‖ ≤ √(card m · card n) · c`; `Matrix.l2_opNorm_le_card_mul_of_norm_apply_le` for a square
  matrix, `‖A‖ ≤ card n · c`.
* `Matrix.l2_opNorm_le_of_apply_eq_ite_sum_sub`: `A_{ab} = δ_{ab} Σ_μ X_{aμ} - Y_{ab}` with
  entries of `X`, `Y` at most `ε` gives `‖A‖ ≤ card n · (card n + 1) · ε`.

## Implementation notes

Mathlib has the converse bound of an entry by the Frobenius norm
(`Matrix.norm_apply_le_frobenius_norm`), but not these.  Mathlib candidates, for
`Mathlib/Analysis/CStarAlgebra/Matrix.lean`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜] [DecidableEq n]

/-- **An entry of a matrix is at most its `L²` operator norm**: `‖A_{ij}‖ ≤ ‖A‖`, the norm of
`A e_j` at `i`.  The same bound for the `C⋆`-matrices of Mathlib is
`CStarMatrix.norm_entry_le_norm`; for the Frobenius norm it is
`Matrix.norm_apply_le_frobenius_norm`. -/
theorem norm_apply_le_l2_opNorm (A : Matrix m n 𝕜) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  calc ‖A i j‖ = ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ EuclideanSpace.single j 1) i‖ := by
        simp [mulVec_single]
    _ ≤ ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ EuclideanSpace.single j 1)‖ :=
        PiLp.norm_apply_le _ _
    _ ≤ ‖A‖ := by simpa using h

/-- **The `L²` operator norm of a matrix is at most its Frobenius norm**:
`‖A‖ ≤ √(Σ_{ij} ‖A_{ij}‖²)`. -/
theorem l2_opNorm_le_sqrt_sum_norm_apply_sq (A : Matrix m n 𝕜) :
    ‖A‖ ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [l2_opNorm_def]
  refine ((EuclideanSpace.basisFun n 𝕜).opNorm_le_sqrt_sum_norm_inner_sq
    (EuclideanSpace.basisFun m 𝕜) _).trans_eq ?_
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **A bound on the entries of a matrix bounds its `L²` operator norm**: if `‖A_{ij}‖ ≤ c` for all
`i, j`, then `‖A‖ ≤ √(card m · card n) · c`. -/
theorem l2_opNorm_le_of_norm_apply_le (A : Matrix m n 𝕜) {c : ℝ} (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ √(Fintype.card m * Fintype.card n) * c := by
  rw [l2_opNorm_def]
  refine (EuclideanSpace.basisFun n 𝕜).opNorm_le_of_norm_inner_le
    (EuclideanSpace.basisFun m 𝕜) _ fun i j ↦ ?_
  simpa [EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct, Pi.single_apply] using h i j

/-- **A bound on the entries of a square matrix bounds its `L²` operator norm**: if `‖A_{ij}‖ ≤ c`
for all `i, j`, then `‖A‖ ≤ card n · c`. -/
theorem l2_opNorm_le_card_mul_of_norm_apply_le (A : Matrix n n 𝕜) {c : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ Fintype.card n * c := by
  simpa only [Real.sqrt_mul_self (Nat.cast_nonneg _)] using l2_opNorm_le_of_norm_apply_le A h

/-- **The `L²` operator norm of a diagonal sum minus a matrix**: if
`A_{ab} = δ_{ab} Σ_μ X_{aμ} - Y_{ab}` with `‖X_{aμ}‖ ≤ ε` and `‖Y_{ab}‖ ≤ ε`, then
`‖A‖ ≤ card n · (card n + 1) · ε`.  The entries of the symbol of a quadratic form in the
discrete curl are of this shape. -/
theorem l2_opNorm_le_of_apply_eq_ite_sum_sub {A : Matrix n n 𝕜} {X Y : n → n → 𝕜} {ε : ℝ}
    (hA : ∀ a b, A a b = (if a = b then ∑ μ, X a μ else 0) - Y a b)
    (hX : ∀ a μ, ‖X a μ‖ ≤ ε) (hY : ∀ a b, ‖Y a b‖ ≤ ε) :
    ‖A‖ ≤ Fintype.card n * (Fintype.card n + 1) * ε := by
  rw [mul_assoc]
  refine l2_opNorm_le_card_mul_of_norm_apply_le A fun a b ↦ ?_
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hY a a)
  rw [hA, add_mul, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hY a b))
  split_ifs
  · refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) ↦ hX a μ
  · rw [norm_zero]
    positivity

end Matrix
