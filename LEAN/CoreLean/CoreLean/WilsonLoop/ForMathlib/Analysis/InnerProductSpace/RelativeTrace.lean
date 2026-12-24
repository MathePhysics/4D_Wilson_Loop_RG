module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.RelativeTrace

@[expose] public section

/-!
# Traces relative to the inner product, in an orthonormal basis

On a finite-dimensional real inner product space `E`, an orthonormal basis is orthonormal for the
bilinear form `innerₗ E`, so the statements of
`CoreLean/WilsonLoop/ForMathlib/LinearAlgebra/BilinearForm/RelativeTrace.lean` on bases which are
orthonormal for a bilinear form apply to it:

* the trace of a bilinear form `Φ` relative to the inner product is `∑ᵢ Φ bᵢ bᵢ`;
* for a real bilinear map `β` with values in any real vector space, `∑ᵢ β bᵢ bᵢ` does not depend
  on the orthonormal basis.

For a continuous bilinear map with values in a normed space the second sum is
`ContinuousLinearMap.bilinTrace` (`ContinuousLinearMap.bilinTrace_eq_sum`), defined through the
canonical covariant tensor; the statement here needs neither continuity nor a norm on the values.

## Main statements

* `OrthonormalBasis.innerₗ_toBasis_eq_ite`: `⟪bᵢ, bⱼ⟫ = δᵢⱼ`, for the form `innerₗ E`.
* `LinearMap.BilinForm.relTrace_innerₗ_eq_sum`: `relTrace Φ (innerₗ E) = ∑ᵢ Φ bᵢ bᵢ`.
* `OrthonormalBasis.sum_apply_self_eq`: `∑ᵢ β bᵢ bᵢ = ∑ⱼ β b'ⱼ b'ⱼ` for two orthonormal bases.

A Mathlib candidate.
-/

open LinearMap (BilinForm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- An orthonormal basis is orthonormal for the bilinear form `innerₗ E`. -/
theorem OrthonormalBasis.innerₗ_toBasis_eq_ite [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (i j : ι) : innerₗ E (b.toBasis i) (b.toBasis j) = if i = j then 1 else 0 := by
  simpa using b.inner_eq_ite i j

variable [FiniteDimensional ℝ E]

/-- **The trace of `Φ` relative to the inner product** is `∑ᵢ Φ bᵢ bᵢ` for every orthonormal
basis `(bᵢ)`. -/
theorem LinearMap.BilinForm.relTrace_innerₗ_eq_sum (Φ : BilinForm ℝ E)
    (b : OrthonormalBasis ι ℝ E) : relTrace Φ (innerₗ E) = ∑ i, Φ (b i) (b i) := by
  classical
  simpa using relTrace_eq_sum_of_orthonormal Φ b.innerₗ_toBasis_eq_ite

/-- **A sum over an orthonormal basis does not depend on the basis**: `∑ᵢ β bᵢ bᵢ` is the same for
all orthonormal bases `(bᵢ)`, for a real bilinear map `β` with values in any real vector space
(`LinearMap.BilinForm.sum_apply_self_eq_of_orthonormal`; for continuous `β` with normed values,
see also `ContinuousLinearMap.bilinTrace_eq_sum`). -/
theorem OrthonormalBasis.sum_apply_self_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    (β : E →ₗ[ℝ] E →ₗ[ℝ] W) {ι' : Type*} [Fintype ι'] (b : OrthonormalBasis ι ℝ E)
    (b' : OrthonormalBasis ι' ℝ E) : ∑ i, β (b i) (b i) = ∑ i, β (b' i) (b' i) := by
  classical
  simpa using LinearMap.BilinForm.sum_apply_self_eq_of_orthonormal β b.innerₗ_toBasis_eq_ite
    b'.innerₗ_toBasis_eq_ite
