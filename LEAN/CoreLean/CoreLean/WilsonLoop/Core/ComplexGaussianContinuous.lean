module

public import CoreLean.WilsonLoop.Core.ComplexGaussianHolomorphic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.ParametricIntegral

/-!
# Limits of the tilted complex Gaussian integral

The tilted integral `e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-w} Φ dν_Q`
(`ProbabilityTheory.complexGaussianTiltedIntegral`), the conditioned term of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:conditioned-term`), converges along a filter if the
form, the functional and, at almost every point, the integrand converge with uniform bounds.  It is
the counterpart for limits of `ProbabilityTheory.differentiableOn_complexGaussianTiltedIntegral`,
and serves the last statement of `lem:activity-term` (the step F of its proof).

## Main statements

* `ProbabilityTheory.tendsto_complexGaussianTiltedIntegral`: the tilted integrals converge.

## References

* Core, `lem:activity-term` (the proof, step F), `eq:conditioned-term`, `lem:complex-gaussian`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

/-- **The tilted integrals converge** (Core, `lem:activity-term`, the proof, step F, for the
conditioned term of `eq:conditioned-term`): under the hypotheses of
`tendsto_integral_cexp_neg_half_sub_smul`, for forms in `𝒬`, the integrals
`e^{-⟨w_x, Q_x⁻¹w_x⟩/2} ∫ e^{-w_x} Φ_x dν_{Q_x}` converge to that of the limits. -/
theorem ProbabilityTheory.tendsto_complexGaussianTiltedIntegral {X E V G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {l : Filter X} [l.IsCountablyGenerated] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] V) {Q : X → E →L[ℝ] E →L[ℝ] ℂ} {Q₀ : E →L[ℝ] E →L[ℝ] ℂ} {w : X → E →L[ℝ] ℂ}
    {w₀ : E →L[ℝ] ℂ} {Φ : X → E → G} {Φ₀ : E → G} {q α C W : ℝ}
    (hQ : ∀ A, Tendsto (fun x ↦ Q x A A) l (𝓝 (Q₀ A A)))
    (hw : ∀ A, Tendsto (fun x ↦ w x A) l (𝓝 (w₀ A)))
    (hΦ : ∀ᵐ A ∂μ, Tendsto (fun x ↦ Φ x A) l (𝓝 (Φ₀ A)))
    (hQ₀ : Q₀ ∈ complexGaussianForms E) (hQm : ∀ᶠ x in l, Q x ∈ complexGaussianForms E)
    (hq : 0 < q) (hαq : α < q)
    (hb : ∀ᶠ x in l, IsGaussianBounded μ e (Q x) (w x) (Φ x) q α C W) :
    Tendsto (fun x ↦ complexGaussianTiltedIntegral μ (Q x) (w x) (Φ x)) l
      (𝓝 (complexGaussianTiltedIntegral μ Q₀ w₀ Φ₀)) := by
  have h₁ : Tendsto (fun x ↦ ∫ A, Complex.exp (-Q x A A / 2 - w x A) ∂μ) l
      (𝓝 (∫ A, Complex.exp (-Q₀ A A / 2 - w₀ A) ∂μ)) := by
    simpa using tendsto_integral_cexp_neg_half_sub_smul μ e hQ hw
      (.of_forall fun _ ↦ tendsto_const_nhds) hq (hb.mono fun _ hx ↦ hx.one)
  rw [complexGaussianTiltedIntegral_eq_inv_smul μ hQ₀]
  exact ((h₁.inv₀ (integral_cexp_neg_half_sub_ne_zero μ hQ₀ w₀)).smul
    (tendsto_integral_cexp_neg_half_sub_smul μ e hQ hw hΦ hαq hb)).congr'
      (hQm.mono fun x hx ↦ (complexGaussianTiltedIntegral_eq_inv_smul μ hx (w x) (Φ x)).symm)
