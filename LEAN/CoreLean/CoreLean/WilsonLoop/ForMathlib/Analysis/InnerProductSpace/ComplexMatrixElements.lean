module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Analytic.Constructions

/-!
# The matrix elements of a real operator as the real parts of a complex bilinear form

Let `K : E → E'` be a linear map between real inner product spaces, and `b`, `b'` orthonormal
bases of `E'` and `E`.  A complex matrix `A` whose entries have the real parts
`Re A_{ij} = ⟪b_i, K b'_j⟫` defines the complex bilinear form `β(u, w) = x_u ⬝ᵥ A y_w` on
`E' × E`, `x_u = (⟪b_i, u⟫)_i` and `y_w = (⟪b'_j, w⟫)_j` the coordinates read in `ℂ`, which
extends the matrix elements of `K`: `Re β(u, w) = ⟪u, K w⟫`, and `|β(u, w)| ≤ ‖A‖ ‖u‖ ‖w‖` for the
`L²` operator norm of `A`.  This is the form in which the
matrix elements of a family of real operators are the real parts of holomorphic functions: the
entries of `A` are holomorphic, those of `K` only their real parts.

## Main statements

* `OrthonormalBasis.inner_eq_sum_repr_mul_inner`:
  `⟪u, K w⟫ = Σ_{i,j} x_u(i) y_w(j) ⟪b_i, K b'_j⟫`.
* `EuclideanSpace.norm_toLp_ofReal`: a real vector has the same `L²` norm read in `ℂ`.
* `Matrix.re_ofReal_dotProduct_mulVec_ofReal`: `Re (x ⬝ᵥ A y) = x ⬝ᵥ (Re A) y` for real `x`, `y`.
* `OrthonormalBasis.re_ofReal_repr_dotProduct_mulVec`: `Re β(u, w) = ⟪u, K w⟫`.
* `OrthonormalBasis.norm_ofReal_repr_dotProduct_mulVec_le`: `|β(u, w)| ≤ ‖A‖ ‖u‖ ‖w‖`.
* `Matrix.analyticAt_dotProduct_mulVec`: `x ⬝ᵥ A(z) y` is analytic where the entries of `A(z)` are.

## Implementation notes

Mathlib candidates: the first for `Mathlib/Analysis/InnerProductSpace/PiL2.lean`, the second and
third next to `Matrix.l2_opNorm_mulVec`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

variable {ι κ m n E E' : Type*} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]

namespace OrthonormalBasis

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E']

/-- **An inner product `⟪u, K w⟫` in the entries of `K` in orthonormal bases**:
`⟪u, K w⟫ = Σ_{i,j} ⟪b_i, u⟫ ⟪b'_j, w⟫ ⟪b_i, K b'_j⟫`. -/
theorem inner_eq_sum_repr_mul_inner (b : OrthonormalBasis ι ℝ E') (b' : OrthonormalBasis κ ℝ E)
    (K : E →ₗ[ℝ] E') (u : E') (w : E) :
    ⟪u, K w⟫ = ∑ i, ∑ j, b.repr u i * b'.repr w j * ⟪b i, K (b' j)⟫ := by
  conv_lhs => rw [← b.sum_repr u, ← b'.sum_repr w]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end OrthonormalBasis

namespace EuclideanSpace

/-- A real vector has the same `L²` norm when read in `ℂ`. -/
theorem norm_toLp_ofReal (x : n → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ (x i : ℂ))‖ = ‖WithLp.toLp 2 x‖ := by
  simp only [EuclideanSpace.norm_eq, Complex.norm_real]

end EuclideanSpace

namespace Matrix

/-- **The real part of a complex bilinear form at real vectors**: `Re (x ⬝ᵥ A y) = x ⬝ᵥ (Re A) y`
for real `x` and `y`. -/
theorem re_ofReal_dotProduct_mulVec_ofReal (A : Matrix m n ℂ) (x : m → ℝ) (y : n → ℝ) :
    ((fun i ↦ (x i : ℂ)) ⬝ᵥ (A *ᵥ fun j ↦ (y j : ℂ))).re = x ⬝ᵥ (A.map Complex.re *ᵥ y) := by
  simp only [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum, map_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  ring

/-- **The bilinear forms of an analytic family of matrices are analytic**: `z ↦ x ⬝ᵥ A(z) y` is
analytic at `z₀` if the entries of `A(z)` are. -/
theorem analyticAt_dotProduct_mulVec {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {A : F → Matrix m n 𝕜} {z₀ : F}
    (h : ∀ i j, AnalyticAt 𝕜 (fun z ↦ A z i j) z₀) (x : m → 𝕜) (y : n → 𝕜) :
    AnalyticAt 𝕜 (fun z ↦ x ⬝ᵥ (A z *ᵥ y)) z₀ := by
  simp only [dotProduct, mulVec]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ ↦ (h i j).mul analyticAt_const)

end Matrix

namespace OrthonormalBasis

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E'] (b : OrthonormalBasis ι ℝ E') (b' : OrthonormalBasis κ ℝ E)

/-- **The complex bilinear form of a matrix extends the matrix elements of a real linear map**:
if the entries of the complex matrix `A` have the real parts `Re A_{ij} = ⟪b_i, K b'_j⟫`, then
`Re (x_u ⬝ᵥ A y_w) = ⟪u, K w⟫`, `x_u = (⟪b_i, u⟫)_i` and `y_w = (⟪b'_j, w⟫)_j` the coordinates
read in `ℂ`. -/
theorem re_ofReal_repr_dotProduct_mulVec {K : E →ₗ[ℝ] E'} {A : Matrix ι κ ℂ}
    (h : ∀ i j, (A i j).re = ⟪b i, K (b' j)⟫) (u : E') (w : E) :
    ((fun i ↦ (b.repr u i : ℂ)) ⬝ᵥ (A *ᵥ fun j ↦ (b'.repr w j : ℂ))).re = ⟪u, K w⟫ := by
  rw [Matrix.re_ofReal_dotProduct_mulVec_ofReal, b.inner_eq_sum_repr_mul_inner b' K]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The complex bilinear form of a matrix in the coordinates of orthonormal bases is bounded
by the `L²` operator norm**: `|x_u ⬝ᵥ A y_w| ≤ ‖A‖ ‖u‖ ‖w‖`
(`Matrix.norm_dotProduct_mulVec_le`; the coordinates are isometries). -/
theorem norm_ofReal_repr_dotProduct_mulVec_le [DecidableEq κ] (A : Matrix ι κ ℂ) (u : E')
    (w : E) :
    ‖(fun i ↦ (b.repr u i : ℂ)) ⬝ᵥ (A *ᵥ fun j ↦ (b'.repr w j : ℂ))‖ ≤ ‖A‖ * ‖u‖ * ‖w‖ := by
  refine (Matrix.norm_dotProduct_mulVec_le A _ _).trans_eq ?_
  rw [EuclideanSpace.norm_toLp_ofReal, EuclideanSpace.norm_toLp_ofReal]
  simp only [WithLp.toLp_ofLp, LinearIsometryEquiv.norm_map]

end OrthonormalBasis
