module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormAverageInverseSq
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormBlockFormInverse
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationTranslation

/-!
# The covariance of an average of intertwining maps of complexifications, and its inverse

Let `σ`, `σ'` be complex representations on complexifications `V`, `V'` of real inner product
spaces, unitary for the extended inner products (`RealForm.IsUnitary`), as the complexifications
of unitary real representations and the translations of the complex fields of a lattice are.  If
an operator `Δ` of `V` and a map `Q : V → V'` intertwine them, so do the covariance of the average
`Q Δ⁻¹ Q^*` (`RealForm.averageCovariance`), the operator `Q Δ⁻² Q^*`
(`RealForm.averageInverseSq`) and the inverse `(Q Δ⁻¹ Q^*)⁻¹`
(`RealForm.blockFormInverse`).

## Main statements

* `Representation.IsIntertwiningMap.realFormAverageCovariance`,
  `Representation.IsIntertwiningMap.realFormAverageInverseSq`,
  `Representation.IsIntertwiningMap.realFormBlockFormInverse`, and their cases
  `Representation.IsIntertwiningMap.realFormAverageCovariance_translation`,
  `Representation.IsIntertwiningMap.realFormAverageInverseSq_translation`,
  `Representation.IsIntertwiningMap.realFormBlockFormInverse_translation` of the translations.

## References

* Core (`BALABAN_CORE.tex`) `eq:unit-form`; Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`
  ("Symbols").
-/

@[expose] public section

open RealForm

namespace Representation.IsIntertwiningMap

section Unitary

variable {G E E' V V' : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {e : RealForm E V}
  {e' : RealForm E' V'} {σ : Representation ℂ G V} {σ' : Representation ℂ G V'}
  {Δ : Module.End ℂ V} {Q : V →ₗ[ℂ] V'}

/-- **The covariance of the average `Q Δ⁻¹ Q^*` of intertwining maps is intertwining**, for
representations unitary for the extended inner products: the inverse and the adjoint are
(`IsIntertwiningMap.ringInverse`, `IsIntertwiningMap.realFormAdjoint`). -/
theorem realFormAverageCovariance (hΔ : σ.IsIntertwiningMap σ Δ) (hQ : σ.IsIntertwiningMap σ' Q)
    (h : e.IsUnitary σ) (h' : e'.IsUnitary σ') :
    σ'.IsIntertwiningMap σ' (e.averageCovariance e' Δ Q) :=
  hQ.comp (hΔ.ringInverse.comp (hQ.realFormAdjoint h h'))

/-- **The average of the squared inverse `Q Δ⁻² Q^*` of intertwining maps is intertwining**
(`RealForm.averageInverseSq`), for representations unitary for the extended inner products. -/
theorem realFormAverageInverseSq (hΔ : σ.IsIntertwiningMap σ Δ) (hQ : σ.IsIntertwiningMap σ' Q)
    (h : e.IsUnitary σ) (h' : e'.IsUnitary σ') :
    σ'.IsIntertwiningMap σ' (e.averageInverseSq e' Δ Q) :=
  e.averageInverseSq_eq_averageCovariance e' Δ Q ▸ (hΔ.comp hΔ).realFormAverageCovariance hQ h h'

/-- **The operator `(Q Δ⁻¹ Q^*)⁻¹` of intertwining maps is intertwining**, for
representations unitary for the extended inner products. -/
theorem realFormBlockFormInverse (hΔ : σ.IsIntertwiningMap σ Δ) (hQ : σ.IsIntertwiningMap σ' Q)
    (h : e.IsUnitary σ) (h' : e'.IsUnitary σ') :
    σ'.IsIntertwiningMap σ' (e.blockFormInverse e' Δ Q) :=
  (hΔ.realFormAverageCovariance hQ h h').ringInverse

end Unitary

section Translation

variable {H X Y E₀ E₁ V₀ V₁ : Type*} [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [Fintype X] [Fintype Y] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (e₀ : RealForm E₀ V₀) (e₁ : RealForm E₁ V₁)
  {Δ : Module.End ℂ (X → V₀)} {Q : (X → V₀) →ₗ[ℂ] (Y → V₁)}

/-- **The covariance of the average of maps commuting with the translations commutes with them**
(`IsIntertwiningMap.realFormAverageCovariance`, `RealForm.isUnitary_translation`). -/
theorem realFormAverageCovariance_translation
    (hΔ : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₀ H X) Δ)
    (hQ : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₁ H Y) Q) :
    (translation ℂ V₁ H Y).IsIntertwiningMap (translation ℂ V₁ H Y)
      ((piLp (fun _ : X ↦ e₀) 2).averageCovariance (piLp (fun _ : Y ↦ e₁) 2) Δ Q) :=
  hΔ.realFormAverageCovariance hQ (isUnitary_translation H X e₀) (isUnitary_translation H Y e₁)

/-- **The operator `Q Δ⁻² Q^*` of maps commuting with the translations commutes with them**
(`IsIntertwiningMap.realFormAverageInverseSq`, `RealForm.isUnitary_translation`). -/
theorem realFormAverageInverseSq_translation
    (hΔ : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₀ H X) Δ)
    (hQ : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₁ H Y) Q) :
    (translation ℂ V₁ H Y).IsIntertwiningMap (translation ℂ V₁ H Y)
      ((piLp (fun _ : X ↦ e₀) 2).averageInverseSq (piLp (fun _ : Y ↦ e₁) 2) Δ Q) :=
  hΔ.realFormAverageInverseSq hQ (isUnitary_translation H X e₀) (isUnitary_translation H Y e₁)

/-- **The operator `(Q Δ⁻¹ Q^*)⁻¹` of maps commuting with the translations commutes with them**
(`IsIntertwiningMap.realFormBlockFormInverse`, `RealForm.isUnitary_translation`). -/
theorem realFormBlockFormInverse_translation
    (hΔ : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₀ H X) Δ)
    (hQ : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₁ H Y) Q) :
    (translation ℂ V₁ H Y).IsIntertwiningMap (translation ℂ V₁ H Y)
      ((piLp (fun _ : X ↦ e₀) 2).blockFormInverse (piLp (fun _ : Y ↦ e₁) 2) Δ Q) :=
  hΔ.realFormBlockFormInverse hQ (isUnitary_translation H X e₀) (isUnitary_translation H Y e₁)

end Translation

end Representation.IsIntertwiningMap
