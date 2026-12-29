module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The test of Schur for the `L²` operator norm of a matrix

If the rows and the columns of a matrix `A` have absolute sums at most `R` and `C`,
`Σ_j ‖A_{ij}‖ ≤ R` and `Σ_i ‖A_{ij}‖ ≤ C`, then its `L²` operator norm
(`Matrix.Norms.L2Operator`) is at most `√(R C)`.  In particular a matrix whose entries are
bounded by a kernel `w` with uniformly summable rows and columns, such as an exponentially
decaying kernel on a lattice, has an `L²` operator norm bounded by the sums of `w`, independently
of the size of the matrix.  Its forms are then bounded through `Matrix.norm_dotProduct_mulVec_le`
and `Matrix.norm_star_dotProduct_mulVec_le` (`Matrix/DotProduct.lean`).

## Main statements

* `Matrix.l2_opNorm_le_sqrt_mul_of_sum_norm_apply_le`: the test of Schur,
  `Σ_j ‖A_{ij}‖ ≤ R`, `Σ_i ‖A_{ij}‖ ≤ C` give `‖A‖ ≤ √(R C)`.
* `Matrix.l2_opNorm_le_of_sum_norm_apply_le`: with row and column sums at most the same
  `R ≥ 0`, `‖A‖ ≤ R`.
* `Matrix.norm_sum_sum_le_sqrt_mul_of_sum_le`, `Matrix.norm_sum_sum_le_of_sum_le`: a bilinear sum
  whose terms are bounded by such a kernel is at most `√(R C) ‖x‖₂ ‖y‖₂`, `C ‖x‖₂ ‖y‖₂`.

## Implementation notes

Mathlib bounds the `L^∞` operator norm by the row sums (`Matrix.linfty_opNorm_def`), and the `L²`
operator norm of a doubly stochastic real matrix by `1`
(`Matrix.l2_opNorm_le_one_of_mem_doublyStochastic`, a special case of the test of Schur, proved
through Birkhoff's theorem); the bound by the Frobenius norm is ours
(`Matrix.l2_opNorm_le_sqrt_sum_norm_apply_sq`, `Matrix/HilbertSchmidt.lean`).  Mathlib has no
test of Schur.  The proof is the usual one: by the inequality of Cauchy–Schwarz with the weights
`‖A_{ij}‖`, `‖(Ax)_i‖² ≤ (Σ_j ‖A_{ij}‖) (Σ_j ‖A_{ij}‖ ‖x_j‖²)`.  Upstream's CoreLean has several
forms of the same argument for its kernels (`CoreLean.Schur.schur`, `SFBounds.schur_scalar`,
`SFProjComp`'s `schur_L2`); this is the form for Mathlib's matrices, a Mathlib candidate for
`Mathlib/Analysis/CStarAlgebra/Matrix.lean`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜] [DecidableEq n]

/-- **The test of Schur**: if the rows and the columns of `A` have absolute sums at most `R` and
`C`, `Σ_j ‖A_{ij}‖ ≤ R` for every `i` and `Σ_i ‖A_{ij}‖ ≤ C` for every `j`, then the `L²` operator
norm of `A` is at most `√(R C)`. -/
theorem l2_opNorm_le_sqrt_mul_of_sum_norm_apply_le (A : Matrix m n 𝕜) {R C : ℝ}
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ C) : ‖A‖ ≤ √(R * C) := by
  -- a matrix with no rows or no columns is `0`
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim A 0, norm_zero]
    exact Real.sqrt_nonneg _
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · rw [Subsingleton.elim A 0, norm_zero]
    exact Real.sqrt_nonneg _
  have hR : 0 ≤ R := (Finset.sum_nonneg fun j _ ↦ norm_nonneg (A i₀ j)).trans (hrow i₀)
  have hC : 0 ≤ C := (Finset.sum_nonneg fun i _ ↦ norm_nonneg (A i j₀)).trans (hcol j₀)
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ _
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hC), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  -- one row: `‖(Ax)_i‖² ≤ R Σ_j ‖A_{ij}‖ ‖x_j‖²`, by Cauchy–Schwarz with the weights `‖A_{ij}‖`
  have hrow' : ∀ i, ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ R * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 := fun i ↦ by
    have h1 : ‖(A *ᵥ x.ofLp) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
    have h2 : (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ ↦ norm_nonneg _)
        (fun j _ ↦ by positivity) (fun j _ ↦ le_of_eq (by ring))
    calc ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 := by gcongr
      _ ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 := h2
      _ ≤ R * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ ↦ by positivity)
  calc ∑ i, ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ ∑ i, R * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow' i
    _ = R * ∑ j, (∑ i, ‖A i j‖) * ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ R * ∑ j, C * ‖x j‖ ^ 2 := by gcongr with j; exact hcol j
    _ = R * C * ∑ j, ‖x j‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- **The test of Schur with equal row and column bounds**: if the rows and the columns of `A`
have absolute sums at most `R ≥ 0`, then `‖A‖ ≤ R`.  This is the case of a kernel bounded by a
symmetric kernel `w`, `‖A_{ij}‖ ≤ w(i, j) = w(j, i)`, with `Σ_j w(i, j) ≤ R`. -/
theorem l2_opNorm_le_of_sum_norm_apply_le (A : Matrix m n 𝕜) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ R) : ‖A‖ ≤ R :=
  (l2_opNorm_le_sqrt_mul_of_sum_norm_apply_le A hrow hcol).trans_eq (Real.sqrt_mul_self hR)

/-- **The test of Schur for a bilinear form**: if `‖t i j‖ ≤ K i j x_i y_j` with `K ≥ 0`, the row
sums of `K` at most `R` and its column sums at most `C`, then
`‖∑ i, ∑ j, t i j‖ ≤ √(R C) ‖x‖₂ ‖y‖₂`. -/
theorem norm_sum_sum_le_sqrt_mul_of_sum_le {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (t : ι → κ → E) (K : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) {R C : ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (ht : ∀ i j, ‖t i j‖ ≤ K i j * x i * y j)
    (hrow : ∀ i, ∑ j, K i j ≤ R) (hcol : ∀ j, ∑ i, K i j ≤ C) :
    ‖∑ i, ∑ j, t i j‖ ≤ √(R * C) * (√(∑ i, x i ^ 2) * √(∑ j, y j ^ 2)) := by
  classical
  have hn : ‖K‖ ≤ √(R * C) := Matrix.l2_opNorm_le_sqrt_mul_of_sum_norm_apply_le K
    (by simpa only [Real.norm_of_nonneg (hK _ _)] using hrow)
    (by simpa only [Real.norm_of_nonneg (hK _ _)] using hcol)
  have hy := (Matrix.l2_opNorm_mulVec K (WithLp.toLp 2 y)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have h := (real_inner_le_norm (WithLp.toLp 2 x : EuclideanSpace ℝ ι)
    (WithLp.toLp 2 (K *ᵥ y))).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  calc ‖∑ i, ∑ j, t i j‖ ≤ ∑ i, ∑ j, K i j * x i * y j :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ht i j))
    _ = inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 (K *ᵥ y)) := by
        simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ _ := h.trans_eq (by
        simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
        ring)

/-- **The test of Schur for a bilinear form with equal row and column bounds**
(`Matrix.norm_sum_sum_le_sqrt_mul_of_sum_le`). -/
theorem norm_sum_sum_le_of_sum_le {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (t : ι → κ → E) (K : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ i j, 0 ≤ K i j) (ht : ∀ i j, ‖t i j‖ ≤ K i j * x i * y j)
    (hrow : ∀ i, ∑ j, K i j ≤ C) (hcol : ∀ j, ∑ i, K i j ≤ C) :
    ‖∑ i, ∑ j, t i j‖ ≤ C * (√(∑ i, x i ^ 2) * √(∑ j, y j ^ 2)) := by
  simpa only [Real.sqrt_mul_self hC] using
    norm_sum_sum_le_sqrt_mul_of_sum_le t K x y hK ht hrow hcol

end Matrix
