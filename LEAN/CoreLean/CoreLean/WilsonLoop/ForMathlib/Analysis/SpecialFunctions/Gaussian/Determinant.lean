module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Spectrum
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# The Gaussian integral of a positive definite operator: `(2π)^{n/2} det(A)^{-1/2}`

For a positive invertible linear map `A` of a finite-dimensional real inner product space `E`
(`A.IsPositive`, `IsUnit A`; equivalently symmetric with `0 < ⟪x, A x⟫` for `x ≠ 0`) and the volume
of `E`,

`∫ e^{-⟪x, A x⟫/2} dx = (2π)^{dim E / 2} / √(det A)`.

The proof diagonalises `A` in an orthonormal eigenbasis, a measure-preserving change of variables,
and reduces to a product of one-dimensional Gaussian integrals.

## Main statements

* `LinearMap.IsPositive.integral_exp_neg_inner_div_two`: the Gaussian integral.
* `integral_exp_neg_inner_div_two_pos`: it is positive for every operator `A` whose form is
  positive definite, symmetric or not, and every Haar measure.

## Implementation notes

The argument is that of `GaussianBlockSpin.integral_exp_neg_half_inner` in upstream's library
`LEAN/Libraries/GaussianBlockSpin` (a separate Lake project, not a dependency of `CoreLean`).
Upstream's `CoreLean/Vendor/GaussianIntegral.lean` has the matrix form
`Balaban.integral_cexp_quadratic_form` on `ι → ℝ`, with a complex linear term; the
basis-free form here is the one needed on subspaces (the kernel of a constraint) and on the
targets of linear maps, which carry no preferred coordinates.

A Mathlib candidate, for `Mathlib/Analysis/SpecialFunctions/Gaussian/`.

## References

* Core `lem:determinant-polymers`, through [WL] `lem:zero-coupling-family`: the Gaussian
  integrals `(2π)^{n/2} det(Γ)^{-1/2}` of the fluctuation field.
-/

@[expose] public section

open MeasureTheory Real Module
open scoped RealInnerProductSpace

namespace LinearMap.IsPositive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →ₗ[ℝ] E}

/-- In an orthonormal eigenbasis of a symmetric map `A`, the form `⟪x, A x⟫` is diagonal. -/
private theorem inner_repr_symm_eigenvectorBasis (hA : A.IsSymmetric) {n : ℕ}
    (hn : finrank ℝ E = n) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪(hA.eigenvectorBasis hn).repr.symm y, A ((hA.eigenvectorBasis hn).repr.symm y)⟫ =
      ∑ i, hA.eigenvalues hn i * y i ^ 2 := by
  set b := hA.eigenvectorBasis hn
  set v := b.repr.symm y
  have hv : b.repr v = y := by simp [v]
  rw [← b.repr.inner_map_map v (A v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.eigenvectorBasis_apply_self_apply hn v i, hv]
  simp only [conj_trivial, RCLike.inner_apply, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- `∏ᵢ √(π / (cᵢ / 2)) = (2π)^{n/2} / √(∏ᵢ cᵢ)` for positive `cᵢ`. -/
private theorem prod_sqrt_pi_div {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    ∏ i, √(π / (c i / 2)) = (2 * π) ^ ((n : ℝ) / 2) / √(∏ i, c i) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have h1 : ∀ i, √(π / (c i / 2)) = √(2 * π) / √(c i) := fun i ↦ by
    rw [div_div_eq_mul_div, mul_comm, sqrt_div h2π]
  have h2 : √(2 * π) ^ n = (2 * π) ^ ((n : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul h2π, one_div_mul_eq_div]
  rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, h2, sqrt_prod _ fun i _ ↦ (hc i).le]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian integral of a positive invertible operator** `A`:
`∫ e^{-⟪x, A x⟫/2} dx = (2π)^{dim E / 2} / √(det A)`. -/
theorem integral_exp_neg_inner_div_two (hA : A.IsPositive) (hA' : IsUnit A) :
    ∫ x : E, exp (-⟪x, A x⟫ / 2) = (2 * π) ^ ((finrank ℝ E : ℝ) / 2) / √(LinearMap.det A) := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E = n := ⟨_, rfl⟩
  have hS := hA.isSymmetric
  have hc : ∀ i, 0 < hS.eigenvalues hn i := hA.eigenvalues_pos hA' hn
  rw [← (hS.eigenvectorBasis hn).measurePreserving_repr_symm.integral_comp
    (hS.eigenvectorBasis hn).repr.symm.toHomeomorph.measurableEmbedding]
  simp_rw [inner_repr_symm_eigenvectorBasis hS hn]
  set c := hS.eigenvalues hn
  -- the diagonal integral is a product of one-dimensional ones
  have hprod : (fun y : EuclideanSpace ℝ (Fin n) ↦ exp (-(∑ i, c i * y i ^ 2) / 2)) =
      fun y ↦ ∏ i, exp (-(c i / 2) * y i ^ 2) := by
    funext y
    rw [← exp_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hprod, ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding,
    integral_fintype_prod_volume_eq_prod (fun i t ↦ exp (-(c i / 2) * t ^ 2)),
    hS.det_eq_prod_eigenvalues hn, hn]
  simp_rw [integral_gaussian]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using prod_sqrt_pi_div hc

end LinearMap.IsPositive

section Pos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian integral of an operator with a positive definite form is positive**, for every
Haar measure: `0 < ∫ e^{-⟪x, A x⟫/2} dμ(x)` if `0 < ⟪x, A x⟫` for `x ≠ 0`; `A` need not be
symmetric (`QuadraticMap.PosDef.integral_exp_neg_half_pos` for the form `x ↦ ⟪x, A x⟫`). -/
theorem integral_exp_neg_inner_div_two_pos {A : E →ₗ[ℝ] E} (h : ∀ x ≠ 0, 0 < ⟪x, A x⟫)
    (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < ∫ x, exp (-⟪x, A x⟫ / 2) ∂μ :=
  QuadraticMap.PosDef.integral_exp_neg_half_pos
    (Q := LinearMap.BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)) h μ

end Pos
