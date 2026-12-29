module

public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace of a vector-valued bilinear map on a real inner product space

Let `E` be a finite-dimensional real inner product space and `B : E →L[ℝ] E →L[ℝ] V` a continuous
bilinear map with values in a real normed space `V`.  Its trace with respect to the inner product
is `tr B = ∑ᵢ B (bᵢ) (bᵢ)` for any orthonormal basis `b` of `E`; in coordinates, for a matrix
`B_μν`, it is `∑_μ B_μμ`.  It is defined without a basis, as `B` applied to the canonical
covariant tensor `∑ᵢ bᵢ ⊗ bᵢ` of `E` (`InnerProductSpace.canonicalCovariantTensor`), the
construction by which Mathlib defines the Laplacian: `Δ f x` is the trace of the second derivative
of `f` at `x` (`InnerProductSpace.laplacian_apply_eq_bilinTrace`).

## Main definitions

* `ContinuousLinearMap.bilinTraceₗ`, `ContinuousLinearMap.bilinTrace B`: the trace of `B`, as a
  linear map in `B` and as a value.
* `Matrix.toEuclideanBilin M`: the bilinear map `(x, y) ↦ ∑_μν x_μ y_ν M_μν` on
  `EuclideanSpace ℝ ι` of a matrix with entries in `V`.

## Main statements

* `OrthonormalBasis.map_eq_sum_inner_smul`,
  `OrthonormalBasis.apply_apply_eq_sum_inner_mul_inner_smul`: linear and bilinear maps in an
  orthonormal basis.
* `ContinuousLinearMap.bilinTrace_eq_sum`: `tr B = ∑ᵢ B (bᵢ) (bᵢ)` for every orthonormal basis.
* `ContinuousLinearMap.bilinTrace_eq_sum_single`: `tr B = ∑ᵢ B eᵢ eᵢ` on `EuclideanSpace ℝ ι`.
* `ContinuousLinearMap.bilinTrace_flip`: `tr Bᵀ = tr B`.
* `InnerProductSpace.laplacian_apply_eq_bilinTrace`: `Δ f x = tr D²f(x)`.
* `Matrix.bilinTrace_toEuclideanBilin`: `tr M = ∑_μ M_μμ`.

## References

* Balaban supplement, `lem:angular-coefficient`: the trace `δ_μν B_μν` of the form
  `B_μν = ⟨b̄_μ, b_ν⟩` of a mode of the background, in `⟨f₂⟩ = -⅓ (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`.
-/

@[expose] public section

open InnerProductSpace TensorProduct
open scoped InnerProductSpace

noncomputable section

/-! ### Linear and bilinear maps in an orthonormal basis -/

namespace OrthonormalBasis

variable {𝕜 E V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)

/-- **A linear map in an orthonormal basis**: `L x = ∑ᵢ ⟪bᵢ, x⟫ L bᵢ`. -/
theorem map_eq_sum_inner_smul [AddCommMonoid V] [Module 𝕜 V] {F : Type*} [FunLike F E V]
    [LinearMapClass F 𝕜 E V] (L : F) (x : E) : L x = ∑ i, ⟪b i, x⟫_𝕜 • L (b i) := by
  conv_lhs => rw [← b.sum_repr' x]
  simp

/-- **A bilinear map in an orthonormal basis**: `B x y = ∑ᵢ ∑ⱼ ⟪bᵢ, x⟫ ⟪bⱼ, y⟫ B bᵢ bⱼ`. -/
theorem apply_apply_eq_sum_inner_mul_inner_smul [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (B : E →L[𝕜] E →L[𝕜] V) (x y : E) :
    B x y = ∑ i, ∑ j, (⟪b i, x⟫_𝕜 * ⟪b j, y⟫_𝕜) • B (b i) (b j) := by
  rw [b.map_eq_sum_inner_smul B x, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, b.map_eq_sum_inner_smul (B (b i)) y, Finset.smul_sum]
  simp_rw [smul_smul]

end OrthonormalBasis

namespace ContinuousLinearMap

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (E V) in
/-- **The trace of bilinear maps** `B : E →L[ℝ] E →L[ℝ] V` with respect to the inner product of
`E`, as a linear map in `B`: `B ↦ B (∑ᵢ bᵢ ⊗ bᵢ)`, the value of `B` at the canonical covariant
tensor of `E`. -/
def bilinTraceₗ : (E →L[ℝ] E →L[ℝ] V) →ₗ[ℝ] V :=
  LinearMap.applyₗ (canonicalCovariantTensor E) ∘ₗ (lift.equiv (.id ℝ) E E V).toLinearMap ∘ₗ
    toLinearMap₁₂

/-- **The trace of a bilinear map** `B : E →L[ℝ] E →L[ℝ] V` with respect to the inner product of
`E`: `B` applied to the canonical covariant tensor `∑ᵢ bᵢ ⊗ bᵢ` of `E`, that is `∑ᵢ B bᵢ bᵢ` for
any orthonormal basis `b` (`bilinTrace_eq_sum`).  For `B = D²f(x)` it is the Laplacian
(`InnerProductSpace.laplacian_apply_eq_bilinTrace`). -/
def bilinTrace (B : E →L[ℝ] E →L[ℝ] V) : V :=
  bilinTraceₗ E V B

@[simp]
theorem bilinTraceₗ_apply (B : E →L[ℝ] E →L[ℝ] V) : bilinTraceₗ E V B = B.bilinTrace :=
  rfl

theorem bilinTrace_def (B : E →L[ℝ] E →L[ℝ] V) :
    B.bilinTrace = lift (toLinearMap₁₂ B) (canonicalCovariantTensor E) :=
  rfl

/-- **The trace in an orthonormal basis**: `tr B = ∑ᵢ B bᵢ bᵢ`. -/
theorem bilinTrace_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] V) : B.bilinTrace = ∑ i, B (b i) (b i) := by
  simp [bilinTrace_def, canonicalCovariantTensor_eq_sum E b]

/-- **The trace in coordinates**: `tr B = ∑ᵢ B eᵢ eᵢ` on `EuclideanSpace ℝ ι`. -/
theorem bilinTrace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] V) :
    B.bilinTrace = ∑ i, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  simp [bilinTrace_eq_sum (EuclideanSpace.basisFun ι ℝ)]

@[simp]
theorem bilinTrace_zero : (0 : E →L[ℝ] E →L[ℝ] V).bilinTrace = 0 :=
  map_zero (bilinTraceₗ E V)

@[simp]
theorem bilinTrace_add (B C : E →L[ℝ] E →L[ℝ] V) :
    (B + C).bilinTrace = B.bilinTrace + C.bilinTrace :=
  map_add (bilinTraceₗ E V) B C

@[simp]
theorem bilinTrace_smul (r : ℝ) (B : E →L[ℝ] E →L[ℝ] V) :
    (r • B).bilinTrace = r • B.bilinTrace :=
  map_smul (bilinTraceₗ E V) r B

@[simp]
theorem bilinTrace_neg (B : E →L[ℝ] E →L[ℝ] V) : (-B).bilinTrace = -B.bilinTrace :=
  map_neg (bilinTraceₗ E V) B

@[simp]
theorem bilinTrace_sub (B C : E →L[ℝ] E →L[ℝ] V) :
    (B - C).bilinTrace = B.bilinTrace - C.bilinTrace :=
  map_sub (bilinTraceₗ E V) B C

theorem bilinTrace_sum {ι : Type*} (s : Finset ι) (B : ι → E →L[ℝ] E →L[ℝ] V) :
    (∑ i ∈ s, B i).bilinTrace = ∑ i ∈ s, (B i).bilinTrace :=
  map_sum (bilinTraceₗ E V) B s

/-- **The trace of the transpose**: `tr Bᵀ = tr B`. -/
@[simp]
theorem bilinTrace_flip (B : E →L[ℝ] E →L[ℝ] V) : B.flip.bilinTrace = B.bilinTrace := by
  simp [bilinTrace_eq_sum (stdOrthonormalBasis ℝ E)]

end ContinuousLinearMap

namespace InnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

open Laplacian in
/-- **The Laplacian is the trace of the second derivative**: `Δ f x = tr D²f(x)`. -/
theorem laplacian_apply_eq_bilinTrace (f : E → V) (x : E) :
    Δ f x = (fderiv ℝ (fderiv ℝ f) x).bilinTrace :=
  rfl

end InnerProductSpace

/-! ### Matrices with vector entries -/

namespace Matrix

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The bilinear map of a matrix with entries in `V`**: `(x, y) ↦ ∑_μν x_μ y_ν M_μν` on
`EuclideanSpace ℝ ι`, with `M_μν = B(e_μ, e_ν)` (`toEuclideanBilin_single`). -/
def toEuclideanBilin (M : Matrix ι ι V) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] V :=
  ∑ μ, ∑ ν, (EuclideanSpace.proj μ).smulRight ((EuclideanSpace.proj ν).smulRight (M μ ν))

theorem toEuclideanBilin_apply (M : Matrix ι ι V) (x y : EuclideanSpace ℝ ι) :
    M.toEuclideanBilin x y = ∑ μ, ∑ ν, (x μ * y ν) • M μ ν := by
  simp [toEuclideanBilin, smul_smul]

@[simp]
theorem toEuclideanBilin_single [DecidableEq ι] (M : Matrix ι ι V) (μ ν : ι) :
    M.toEuclideanBilin (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) = M μ ν := by
  simp [toEuclideanBilin_apply, ite_smul]

/-- **The trace of the bilinear map of a matrix** is the trace of the matrix, `∑_μ M_μμ`. -/
@[simp]
theorem bilinTrace_toEuclideanBilin (M : Matrix ι ι V) :
    M.toEuclideanBilin.bilinTrace = M.trace := by
  classical
  simp [ContinuousLinearMap.bilinTrace_eq_sum_single, Matrix.trace]

end Matrix
