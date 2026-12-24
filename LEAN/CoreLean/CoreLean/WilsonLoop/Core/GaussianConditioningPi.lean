module

public import CoreLean.WilsonLoop.Core.GaussianConditioning
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiSumSplitInl

@[expose] public section

/-!
# Conditioning a Gaussian measure on the functions on a set — `lem:gaussian-conditioning`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:fluctuation-identity`(i))
applies `lem:gaussian-conditioning` to the fields on the bonds `S`, split into the fields on a set
`S₀` and those on `S₁ = S \ S₀`.  This file states `eq:gaussian-conditioning` in that form, for a
Gaussian measure on the functions `T → F` on a finite index set and a set `S₀ ⊆ T`, with the
blocks of the form written on the functions on `T`.

## Main statements

* `ProbabilityTheory.integral_comp_restrict_gaussianOfForm_eq_integral_stdGaussian`:
  `∫ Φ(A|_{S₀}) dμ_C(A) = ∫ e^{-⟨w, C₀w⟩/2} ∫ e^{-⟨A₀, w⟩} Φ(A₀) dν_{Γ₀₀}(A₀) dμ₀(X)`,
  `w = Γ(ι ·, 1_{S₁} Tr X)`, `Γ₀₀ = Γ ∘ ι` the restriction of `Γ` along the extension by zero `ι`
  of the functions on `S₀`.

## Implementation notes

The functions on `T` are the pairs of their restrictions to `S₀` and to the complement
`{b // b ∉ S₀}`, through `ContinuousLinearEquiv.piSumSplit` along `Equiv.sumCompl`.  The splitting
carries `μ_C` to the Gaussian measure of the transported form (`map_gaussianOfForm`) and `Tr` to a
square root of its covariance (`map_stdGaussian_eq_gaussianOfForm_iff`), so that the product form
`ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian` applies; its blocks
are then written back on the functions on `T`, with `1_{S₁} Y = S₀ᶜ.piecewise Y 0`.

## References

* Core, `lem:gaussian-conditioning`, `eq:gaussian-conditioning`, the proof of
  `lem:fluctuation-identity`(i).
-/

open MeasureTheory ContinuousLinearMap

noncomputable section

namespace ProbabilityTheory

variable {T F : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℂ G] [CompleteSpace G] {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

/-- **`eq:gaussian-conditioning` for the fields on a set `S₀` and on its complement**
(`lem:gaussian-conditioning`, with `E₁` the functions on `S₀` and `E₂` those on `S₁ = S₀ᶜ`, as in
the proof of `lem:fluctuation-identity`(i)): for the Gaussian measure `μ_C` of a positive definite
form `Γ` on the functions `T → F`, a linear map `Tr` (the Core's `T`) of a Euclidean space with
`Tr Trᵀ = C` (`‖ℓ ∘ Tr‖² = ⟨ℓ, Γ⁻¹ℓ⟩`), the standard Gaussian measure `μ₀`, and a bounded a.e.
strongly measurable `Φ` of the functions on `S₀`,
`∫ Φ(A|_{S₀}) dμ_C(A) = ∫ e^{-⟨w, C₀w⟩/2} ∫ e^{-⟨A₀, w⟩} Φ(A₀) dν_{Γ₀₀}(A₀) dμ₀(X)`.
The form `Γ₀₀ = (Γ ∘ ι)^c` is the restriction of `Γ` along the extension by zero `ι` of the
functions on `S₀`, and `w = Γ^c(ι ·, 1_{S₁} Tr X)`, `1_{S₁} Y = S₀ᶜ.piecewise Y 0`; `ν_{Γ₀₀}` is
formed with any additive Haar measure `μ₁` on the functions on `S₀`. -/
theorem integral_comp_restrict_gaussianOfForm_eq_integral_stdGaussian (S₀ : Finset T)
    (μ₁ : Measure (S₀ → F)) [μ₁.IsAddHaarMeasure] {Γ : QuadraticForm ℝ (T → F)} (hΓ : Γ.PosDef)
    {Tr : E' →L[ℝ] (T → F)}
    (hT : ∀ ℓ : StrongDual ℝ (T → F), ‖ℓ ∘L Tr‖ ^ 2 = Γ.invBilinDual ℓ ℓ)
    {Φ : (S₀ → F) → G} (hΦm : AEStronglyMeasurable Φ volume) {B : ℝ} (hΦB : ∀ x, ‖Φ x‖ ≤ B) :
    ∫ A, Φ (S₀.restrict A) ∂gaussianOfForm Γ =
      ∫ X, complexGaussianTiltedIntegral μ₁
        (Γ.comp (extendByZero ℝ F ((↑) : S₀ → T) : (S₀ → F) →ₗ[ℝ] T → F)).complexForm
        (Γ.complexForm.flip (S₀ᶜ.piecewise (Tr X) 0) ∘L extendByZero ℝ F (↑)) Φ
          ∂stdGaussian E' := by
  set e := ContinuousLinearEquiv.piSumSplit (Equiv.sumCompl (· ∈ S₀)) ℝ F
  set Γ' := Γ.comp (e.symm : (S₀ → F) × ({b // b ∉ S₀} → F) →ₗ[ℝ] T → F)
  have : (volume : Measure ((S₀ → F) × ({b // b ∉ S₀} → F))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hΓ' : Γ'.PosDef := hΓ.comp_of_injective e.symm.injective
  have hmap : (gaussianOfForm Γ).map e = gaussianOfForm Γ' := map_gaussianOfForm Γ e
  -- `T Tᵀ = C` carries over to the split fields: `e T` carries `μ₀` to `e_* μ_C = μ_{Γ'}`
  have hT' : ∀ ℓ, ‖ℓ ∘L (e.toContinuousLinearMap ∘L Tr)‖ ^ 2 = Γ'.invBilinDual ℓ ℓ := by
    refine (map_stdGaussian_eq_gaussianOfForm_iff hΓ').1 ?_
    rw [← hmap, ← map_stdGaussian_eq_gaussianOfForm hΓ hT,
      Measure.map_map e.continuous.measurable Tr.continuous.measurable]
    rfl
  have h₁ : ∫ A, Φ (S₀.restrict A) ∂gaussianOfForm Γ = ∫ y, Φ y.1 ∂gaussianOfForm Γ' := by
    rw [← hmap]
    exact (integral_map_equiv (MeasurableEquiv.piSumSplit (Equiv.sumCompl (· ∈ S₀)) F)
      fun y ↦ Φ y.1).symm
  -- the blocks of `Γ'`, written on the fields on `T`
  have hQ : Γ'.comp (LinearMap.inl ℝ _ _) = Γ.comp (extendByZero ℝ F ((↑) : S₀ → T)) := by
    ext x
    exact congrArg Γ (ContinuousLinearEquiv.piSumSplit_symm_mk_zero x)
  have hw : ∀ X, (Γ'.complexForm.bilinearComp (inl ℝ _ _) (inr ℝ _ _)).flip
      ((e.toContinuousLinearMap ∘L Tr) X).2 =
      Γ.complexForm.flip (S₀ᶜ.piecewise (Tr X) 0) ∘L extendByZero ℝ F (↑) := fun X ↦ by
    have h₀ : e.symm (0, (e (Tr X)).2) = S₀ᶜ.piecewise (Tr X) 0 := by
      rw [ContinuousLinearEquiv.piSumSplit_symm_zero]
      ext b
      change extendByZero ℝ F (Subtype.val : {b // b ∉ S₀} → T) _ b = _
      by_cases hb : b ∈ S₀ <;> simp [hb, e]
    ext x
    simp only [flip_apply, bilinearComp_apply, QuadraticMap.complexForm_apply, Γ',
      QuadraticMap.associated_comp, inl_apply, inr_apply, LinearMap.compl₁₂_apply]
    change ((QuadraticMap.associated Γ (e.symm (x, 0)) (e.symm (0, (e (Tr X)).2)) : ℝ) : ℂ) =
      (QuadraticMap.associated Γ (extendByZero ℝ F (↑) x) (S₀ᶜ.piecewise (Tr X) 0) : ℂ)
    rw [h₀, ContinuousLinearEquiv.piSumSplit_symm_mk_zero]
    rfl
  rw [h₁, integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian μ₁ hΓ' hT' hΦm hΦB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  beta_reduce
  rw [hQ, hw X]

end ProbabilityTheory
