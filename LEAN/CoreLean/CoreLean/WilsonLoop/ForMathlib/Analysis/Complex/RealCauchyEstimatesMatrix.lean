module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ComplexMatrixElements

/-!
# Holomorphic extensions of matrix elements from bounded holomorphic matrices

Cauchy's estimates for a family of operators `f : X → (E →L[ℝ] E')` between real inner product
spaces need holomorphic extensions of its matrix elements `t ↦ ⟪u, f (x + t • v) w⟫`
(`HasBoundedHolomorphicMatrixElements`).  This file supplies them when the operators are given by
complex matrices: if, in orthonormal bases `b` of `E'` and `b'` of `E`, the entries of `f` along a
line are the real parts of the entries of a family `A(z)` of complex matrices, holomorphic and
bounded on `ℓ²` on a disc, then the bilinear forms `x_u ⬝ᵥ A(z) y_w` in the coordinates of `u` and
`w` are holomorphic extensions of the matrix elements, bounded by the same constant
(`OrthonormalBasis.re_ofReal_repr_dotProduct_mulVec`,
`OrthonormalBasis.norm_ofReal_repr_dotProduct_mulVec_le`).

## Main statements

* `HasBoundedHolomorphicMatrixElements.of_re_matrix`: the matrix elements of `f` extend
  holomorphically if the entries of the operators in orthonormal bases are, near `x`, the real
  parts of the entries of holomorphic matrices bounded on `ℓ²`.

## References

* Supplement `S-lem:top-taylor`(ii), proof: the operators at the complex pairs are holomorphic
  with bounds, and "the test of Schur ... gives `‖X^{[n]}‖ ≤ Cβ_n`".
-/

@[expose] public section

open Metric Filter
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {X E E' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  {f : X → E →L[ℝ] E'} {x : X} {ρ M : ℝ}

namespace HasBoundedHolomorphicMatrixElements

/-- **Matrix elements which are real parts of the entries of bounded holomorphic matrices**: let
`b` and `b'` be orthonormal bases of `E'` and `E`.  If along every line `t ↦ x + t • v`,
`‖v‖ ≤ 1`, there is a family `A(z)` of complex matrices, analytic in its entries and of `ℓ²`
operator norm at most `M` on the disc of radius `ρ` about `0`, whose entries at the real points
`t` near `0` have the real parts `Re A(t)_{ij} = ⟪b_i, f (x + t • v) b'_j⟫`, then the matrix
elements of `f` have bounded holomorphic extensions: the bilinear forms `x_u ⬝ᵥ A(z) y_w` in the
coordinates of `b` and `b'` (`OrthonormalBasis.re_ofReal_repr_dotProduct_mulVec`,
`OrthonormalBasis.norm_ofReal_repr_dotProduct_mulVec_le`, `of_re`). -/
theorem of_re_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis ι ℝ E') (b' : OrthonormalBasis κ ℝ E)
    (h : ∀ v : X, ‖v‖ ≤ 1 → ∃ A : ℂ → Matrix ι κ ℂ,
      (∀ z ∈ ball (0 : ℂ) ρ, ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) z) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, (A t i j).re = ⟪b i, f (x + t • v) (b' j)⟫_ℝ) :
    HasBoundedHolomorphicMatrixElements f x ρ M := by
  refine of_re fun v hv ↦ ?_
  obtain ⟨A, hA, hAM, hre⟩ := h v hv
  refine ⟨fun z u w ↦ (fun i ↦ (b.repr u i : ℂ)) ⬝ᵥ (A z *ᵥ fun j ↦ (b'.repr w j : ℂ)),
    fun u w z hz ↦
      (Matrix.analyticAt_dotProduct_mulVec (hA z hz) _ _).differentiableAt.differentiableWithinAt,
    fun z hz u hu w hw ↦ ?_, ?_⟩
  · refine (b.norm_ofReal_repr_dotProduct_mulVec_le b' _ u w).trans ?_
    calc ‖A z‖ * ‖u‖ * ‖w‖ ≤ ‖A z‖ * 1 * 1 := by gcongr
      _ ≤ M := by simpa using hAM z hz
  · filter_upwards [hre] with t ht u w
    exact b.re_ofReal_repr_dotProduct_mulVec b' (K := (f (x + t • v) : E →ₗ[ℝ] E')) ht u w

end HasBoundedHolomorphicMatrixElements
