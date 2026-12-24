module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.FiberIntegral.InnerProductSpace
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

@[expose] public section

/-!
# The δ-constrained Gaussian integral `∫ δ(Tx) e^{-Q(x)/2} dx`

For a surjective linear map `T : E →ₗ[ℝ] F` of finite-dimensional real vector spaces with additive
Haar measures and a quadratic form `Q` on `E`, the *constrained Gaussian integral* is the fibre
integral over `ker T` (`LinearMap.fiberIntegral`)

`Z = ∫ δ(Tx) e^{-Q(x)/2} dx`.

It is the normalisation `Z^{(k)}(U)` of the Gaussian measure of the fluctuation field of a
renormalisation step in [WL] (`eq:gaussian-normalisation`, with `Q = ⟨B, Δ^{(k)}(U) B⟩` and
`T = L Q̃`).  On inner product spaces with their volumes the δ-function is normalised by
`det(T T^*)^{-1/2}` (`LinearMap.fiberIntegral_eq_inv_sqrt_det_smul_integral`), so that

`Z = (2π)^{dim ker T / 2} det(Q|_{ker T})^{-1/2} det(T T^*)^{-1/2}`

for `Q` positive definite on `ker T` (`LinearMap.constrainedGaussianIntegral_eq_of_isSymmetric`).

## Main definitions

* `LinearMap.constrainedGaussianIntegral T Q μ ν`: `∫ δ(Tx) e^{-Q(x)/2} dx`, relative to Haar
  measures `μ` on `E` and `ν` on `F` (by default `volume`).

## Main statements

* `LinearMap.constrainedGaussianIntegral_eq`, `LinearMap.constrainedGaussianIntegral_eq_of_coprod`:
  **the change of variables** of [WL] `lem:zero-coupling-family`: in a chart `x = C x' + h y` with
  `T C = 0`, `T h = id`, `Z = c ∫ e^{-Q(C x')/2} dx'`, `c` the Haar scalar factor of
  `(x', y) ↦ C x' + h y`.
* `LinearMap.constrainedGaussianIntegral_eq_of_triangular`: the same for a constraint which is
  block triangular in a measure-preserving splitting `x ↦ (x', y')`, `T x = A x' + D y'`:
  `Z = c(D)⁻¹ ∫ e^{-Q(x)/2} dx'` at the solutions of `T x = 0`, `c(D)` the Haar factor of `D`.
* `LinearMap.constrainedGaussianIntegral_pos`: `Z > 0` when `T` is surjective and `Q` is positive
  definite on `ker T`.
* `LinearMap.constrainedGaussianIntegral_eq_of_equiv`: `Z` is invariant under measure-preserving
  linear isomorphisms which intertwine the constraints and preserve the forms.
* `LinearMap.constrainedGaussianIntegral_eq_of_isSymmetric`: **the closed form** of `Z`.

## Implementation notes

* **Junk values.**  `Z = 0` when `T` is not surjective, and also when `e^{-Q/2}` is not integrable
  on `ker T` (Bochner integral), for instance when `Q` is not positive definite there.

## References

* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family` (proof).
* Core, `def:unit-form`(iii) (the Gaussian measure `μ_C`, `ProbabilityTheory.gaussianOfForm`).
-/

open MeasureTheory Measure Function Real Module
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace LinearMap

/-! ### The constrained Gaussian integral relative to Haar measures -/

section Haar

variable {E F E' V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
  [AddCommGroup E'] [TopologicalSpace E'] [IsTopologicalAddGroup E'] [MeasurableSpace E']
  [BorelSpace E'] [LocallyCompactSpace E'] [SecondCountableTopology E']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]
  {T : E →ₗ[ℝ] F} (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

variable (T) in
/-- **The δ-constrained Gaussian integral** `∫ δ(Tx) e^{-Q(x)/2} dx` ([WL]
`eq:gaussian-normalisation`): the fibre integral of `e^{-Q/2}` over `ker T`, relative to Haar
measures `μ` on `E` and `ν` on `F` (by default `volume`).  It is positive when `T` is surjective
and `Q` is positive definite on `ker T` (`LinearMap.constrainedGaussianIntegral_pos`).  It is `0`
when `T` is not surjective, and when `e^{-Q/2}` is not integrable on `ker T`. -/
def constrainedGaussianIntegral (Q : QuadraticForm ℝ E) (μ : Measure E := by volume_tac)
    (ν : Measure F := by volume_tac) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : ℝ :=
  T.fiberIntegral (fun x ↦ exp (-Q x / 2)) 0 μ ν

/-- **The constrained Gaussian integral in a chart adapted to `T`**: for a continuous additive
isomorphism `Φ : E' × F ≃ₜ+ E` with `T (Φ (x', y)) = y` and a Haar measure `μ'` on `E'`,
`∫ δ(Tx) e^{-Q(x)/2} dx = c(Φ) ∫ e^{-Q(Φ(x', 0))/2} dμ'(x')`. -/
theorem constrainedGaussianIntegral_eq (Q : QuadraticForm ℝ E) (μ' : Measure E')
    [μ'.IsAddHaarMeasure] (Φ : (E' × F) ≃ₜ+ E) (hΦ : ∀ p, T (Φ p) = p.2) :
    T.constrainedGaussianIntegral Q μ ν =
      Φ.addHaarScalarFactor (μ'.prod ν) μ * ∫ x, exp (-Q (Φ (x, 0)) / 2) ∂μ' :=
  fiberIntegral_eq μ ν μ' Φ hΦ _ 0

/-- **The change of variables of [WL] `lem:zero-coupling-family`**: if `T C = 0`, `T h = id` and
`(x', y) ↦ C x' + h y` is bijective, then `∫ δ(Tx) e^{-Q(x)/2} dx = c ∫ e^{-Q(C x')/2} dμ'(x')`,
`c` the Haar scalar factor of `(x', y) ↦ C x' + h y`, i.e. the inverse of the factor of
`x ↦ (x', T x)` (`ContinuousAddEquiv.addHaarScalarFactor_symm`).  In [WL],
`Q(C x') = ⟨x', Γ x'⟩` with `Γ = C^* Δ^{(k)} C`. -/
theorem constrainedGaussianIntegral_eq_of_coprod (Q : QuadraticForm ℝ E) (μ' : Measure V)
    [μ'.IsAddHaarMeasure] {C : V →ₗ[ℝ] E} {h : F →ₗ[ℝ] E} (hC : T ∘ₗ C = 0) (hh : T ∘ₗ h = id)
    (hbij : Bijective (C.coprod h)) :
    T.constrainedGaussianIntegral Q μ ν =
      ((LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv.toContinuousAddEquiv
        |>.addHaarScalarFactor (μ'.prod ν) μ) * ∫ x, exp (-Q (C x) / 2) ∂μ' := by
  rw [constrainedGaussianIntegral, fiberIntegral_eq_of_coprod μ ν μ' hC hh hbij]
  simp

/-- **The constrained Gaussian integral of a block-triangular constraint**: if a measure-preserving
linear isomorphism `ι : E ≃ V × W` splits `T` as `T x = A x' + D y'`, `(x', y') = ι x`, with `D`
an isomorphism, then

`∫ δ(Tx) e^{-Q(x)/2} dx = c(D)⁻¹ ∫ e^{-Q(ι⁻¹(x', -D⁻¹ A x'))/2} dμ'(x')`,

`c(D)` the Haar scalar factor of `D` (`|det D|` when `W = F` with the same measure,
`ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det`).  This is the computation of [WL]
`lem:zero-coupling-family`: the chart `x ↦ (x', T x)` is block triangular with the diagonal blocks
`1` and `D` (`LinearMap.fiberIntegral_eq_of_triangular`). -/
theorem constrainedGaussianIntegral_eq_of_triangular {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ E) (μ' : Measure V) (ρ : Measure W) [μ'.IsAddHaarMeasure]
    [ρ.IsAddHaarMeasure] (ι : E ≃L[ℝ] V × W) (hι : MeasurePreserving ι μ (μ'.prod ρ))
    (D : W ≃L[ℝ] F) (A : V →L[ℝ] F) (hT : ∀ x, T x = A (ι x).1 + D (ι x).2) :
    T.constrainedGaussianIntegral Q μ ν =
      (D.toContinuousAddEquiv.addHaarScalarFactor ρ ν : ℝ)⁻¹ *
        ∫ x', exp (-Q (ι.symm (x', D.symm (-A x'))) / 2) ∂μ' := by
  simp [constrainedGaussianIntegral, fiberIntegral_eq_of_triangular μ ν μ' ρ ι hι D A hT]

/-- **The constrained Gaussian integral is positive** when `T` is surjective and `Q` is positive
definite on `ker T`. -/
theorem constrainedGaussianIntegral_pos (hT : Surjective T) {Q : QuadraticForm ℝ E}
    (hQ : (Q.comp (ker T).subtype).PosDef) : 0 < T.constrainedGaussianIntegral Q μ ν := by
  obtain ⟨s, hs⟩ := exists_rightInverse_iff_surjective.2 hT
  rw [constrainedGaussianIntegral, fiberIntegral_eq_fiberChart μ ν s hs addHaar]
  simp only [map_zero, add_zero, smul_eq_mul]
  exact mul_pos (NNReal.coe_pos.2 (ContinuousAddEquiv.addHaarScalarFactor_pos _ _ _))
    (hQ.integral_exp_neg_half_pos addHaar)

/-- **The constrained Gaussian integral is invariant under measure-preserving isomorphisms**: if
`e : E ≃ E₂` and `f : F ≃ F₂` are linear, preserve the Haar measures, intertwine the constraints,
`T₂ ∘ e = f ∘ T`, and carry the form `Q₂` to `Q`, `Q₂ ∘ e = Q`, then
`∫ δ(T₂ x) e^{-Q₂(x)/2} dx = ∫ δ(T x) e^{-Q(x)/2} dx` (`LinearMap.fiberIntegral_comp_equiv`). -/
theorem constrainedGaussianIntegral_eq_of_equiv {E₂ F₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
    [FiniteDimensional ℝ F₂]
    {T₂ : E₂ →ₗ[ℝ] F₂} (μ₂ : Measure E₂) (ν₂ : Measure F₂) [μ₂.IsAddHaarMeasure]
    [ν₂.IsAddHaarMeasure] (e : E ≃L[ℝ] E₂) (he : MeasurePreserving e μ μ₂) (f : F ≃L[ℝ] F₂)
    (hf : MeasurePreserving f ν ν₂) (hT : ∀ x, T₂ (e x) = f (T x)) {Q : QuadraticForm ℝ E}
    {Q₂ : QuadraticForm ℝ E₂} (hQ : ∀ x, Q₂ (e x) = Q x) :
    T₂.constrainedGaussianIntegral Q₂ μ₂ ν₂ = T.constrainedGaussianIntegral Q μ ν := by
  rw [constrainedGaussianIntegral, ← map_zero f,
    fiberIntegral_comp_equiv μ ν μ₂ ν₂ e he f hf hT, constrainedGaussianIntegral]
  simp only [Function.comp_def, hQ]

end Haar

/-! ### Inner product spaces: the closed form -/

section InnerProduct

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]
  {T : E →ₗ[ℝ] F}

/-- **The closed form of the constrained Gaussian integral** on inner product spaces: for `T`
surjective, `Q` positive definite on `ker T`, and `A` the symmetric operator of `Q` on `ker T`
(`Q z = ⟪z, A z⟫`),
`∫ δ(Tx) e^{-Q(x)/2} dx = (2π)^{dim ker T / 2} det(A)^{-1/2} det(T T^*)^{-1/2}`. -/
theorem constrainedGaussianIntegral_eq_of_isSymmetric (hT : Surjective T)
    {Q : QuadraticForm ℝ E} (hQ : (Q.comp (ker T).subtype).PosDef) {A : ker T →ₗ[ℝ] ker T}
    (hA : A.IsSymmetric) (hQA : ∀ z : ker T, Q z = ⟪z, A z⟫) :
    T.constrainedGaussianIntegral Q = (2 * π) ^ ((finrank ℝ (ker T) : ℝ) / 2) /
      √(LinearMap.det A) / √(LinearMap.det (T ∘ₗ T.adjoint)) := by
  have hpos : ∀ z, z ≠ 0 → 0 < ⟪z, A z⟫ := fun z hz ↦ hQA z ▸ hQ z hz
  rw [constrainedGaussianIntegral, fiberIntegral_eq_inv_sqrt_det_smul_integral hT (map_zero T)]
  simp_rw [add_zero, hQA]
  rw [(hA.isPositive_of_forall_inner_self_pos hpos).integral_exp_neg_inner_div_two
      (isUnit_of_forall_inner_self_pos hpos), smul_eq_mul, div_div, inv_mul_eq_div, div_div,
    mul_comm (√_)]

end InnerProduct

end LinearMap
