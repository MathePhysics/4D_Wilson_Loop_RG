module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianTilted
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Gaussian measures are invariant under the reflection `x ↦ -x`

The centred Gaussian measures are even: the standard Gaussian measure of a Euclidean space, the
Gaussian measure `μ_Q` of a quadratic form, and the complex Gaussian `ν_Q` of a form, whose tilted
integral `Ψ_Q[w; F]` is therefore unchanged when the functional `w` and the integrand `F` are both
reflected.  This is the step of the Balaban Core's proof of `lem:activity-parameters`(i)
(`Continuum Limit Drafts/BALABAN_CORE.tex`): "the measures `ν_{Q(s)}` and `μ₀` are invariant under
`A ↦ -A` and `X ↦ -X`, their densities being even".

## Main statements

* `ProbabilityTheory.isNegInvariant_stdGaussian`: the standard Gaussian measure is invariant under
  negation.
* `ProbabilityTheory.isNegInvariant_gaussianOfForm`: so is the Gaussian measure `μ_Q` of a
  quadratic form.
* `ProbabilityTheory.complexGaussianTiltedIntegral_neg_comp_neg`: `Ψ_Q[-w; F(-·)] = Ψ_Q[w; F]`,
  for a measure invariant under negation.

## References

* Core, `lem:activity-parameters`(i) and its proof, `eq:conditioned-term`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

/-- **The standard Gaussian measure is invariant under negation**: it is the image of itself under
the linear isometry `x ↦ -x`. -/
instance isNegInvariant_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsNegInvariant :=
  ⟨stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩

/-- **The Gaussian measure `μ_Q` of a quadratic form is invariant under negation**: its density
`e^{-Q/2}` is even and the Haar measure is invariant. -/
instance isNegInvariant_gaussianOfForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (Q : QuadraticForm ℝ E) : (gaussianOfForm Q).IsNegInvariant := by
  refine ⟨?_⟩
  have h := map_gaussianOfForm Q (ContinuousLinearEquiv.neg ℝ)
  have hQ : Q.comp ((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).symm : E →ₗ[ℝ] E) = Q := by
    ext x
    simp
  rw [hQ] at h
  exact h

/-- **The tilted complex Gaussian integral is invariant under the reflection** of the functional
and of the integrand, for a measure invariant under negation (for instance a Haar measure):
`Ψ_Q[-w; F(-·)] = Ψ_Q[w; F]`.  No hypothesis on `Q` or `F`: the form `Q(-x, -y) = Q(x, y)` is
unchanged. -/
theorem complexGaussianTiltedIntegral_neg_comp_neg {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (μ : Measure E) [μ.IsNegInvariant] (Q : E →L[ℝ] E →L[ℝ] ℂ) (w : E →L[ℝ] ℂ) (F : E → G) :
    complexGaussianTiltedIntegral μ Q (-w) (fun x ↦ F (-x)) =
      complexGaussianTiltedIntegral μ Q w F := by
  have he : MeasurePreserving (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) μ μ :=
    Measure.measurePreserving_neg μ
  rw [← he.complexGaussianTiltedIntegral_comp Q w F]
  congr 1
  · ext x y
    simp
  · ext x
    simp

end ProbabilityTheory
