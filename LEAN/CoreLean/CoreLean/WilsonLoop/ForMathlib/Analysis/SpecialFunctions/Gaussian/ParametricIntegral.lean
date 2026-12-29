module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Domination

/-!
# Limits of Gaussian integrals

Let complex forms `Q_x`, functionals `w_x` and integrands `Φ_x` on a finite-dimensional real space
`E` converge along a filter to `Q₀`, `w₀` and `Φ₀`, the forms and the functionals at every point and
the integrands at almost every point.  If, eventually along the filter, `Re Q_x ≥ q‖·‖²`,
`|w_x(A)| ≤ C‖A‖` and `‖Φ_x(A)‖ ≤ W e^{α‖A‖²/2}` with `α < q`, then
`∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dμ(A)` converges to the integral of the limits, by dominated
convergence.  It is the counterpart for limits of
`ProbabilityTheory.differentiableOn_integral_cexp_neg_half_sub_smul`, with the same dominating
function (`ProbabilityTheory.IsGaussianBounded.norm_cexp_smul_le`).

## Main statements

* `ProbabilityTheory.tendsto_integral_cexp_neg_half_sub_smul`: the integrals converge.  Along a
  neighbourhood filter (within a set) of a first-countable space it is the continuity in a
  parameter.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

/-- **Gaussian integrals converge with their forms, functionals and integrands**:
`∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dμ(A)` converges along `l` if `Q_x(A, A)` and `w_x(A)` converge
at every `A`, `Φ_x(A)` at almost every `A`, and the integrals have the bounds `IsGaussianBounded`
with fixed numbers, `α < q`, eventually. -/
theorem ProbabilityTheory.tendsto_integral_cexp_neg_half_sub_smul {X E V G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {l : Filter X} [l.IsCountablyGenerated] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] V) {Q : X → E →L[ℝ] E →L[ℝ] ℂ} {Q₀ : E →L[ℝ] E →L[ℝ] ℂ} {w : X → E →L[ℝ] ℂ}
    {w₀ : E →L[ℝ] ℂ} {Φ : X → E → G} {Φ₀ : E → G} {q α C W : ℝ}
    (hQ : ∀ A, Tendsto (fun x ↦ Q x A A) l (𝓝 (Q₀ A A)))
    (hw : ∀ A, Tendsto (fun x ↦ w x A) l (𝓝 (w₀ A)))
    (hΦ : ∀ᵐ A ∂μ, Tendsto (fun x ↦ Φ x A) l (𝓝 (Φ₀ A))) (hαq : α < q)
    (hb : ∀ᶠ x in l, IsGaussianBounded μ e (Q x) (w x) (Φ x) q α C W) :
    Tendsto (fun x ↦ ∫ A, Complex.exp (-Q x A A / 2 - w x A) • Φ x A ∂μ) l
      (𝓝 (∫ A, Complex.exp (-Q₀ A A / 2 - w₀ A) • Φ₀ A ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (hb.mono fun x hx ↦ (Continuous.aestronglyMeasurable (by fun_prop)).smul
      hx.aestronglyMeasurable)
    (hb.mono fun x hx ↦ .of_forall (hx.norm_cexp_smul_le hαq))
    (integrable_gaussianDominator μ e hαq C W) ?_
  filter_upwards [hΦ] with A hA
  exact (((hQ A).neg.div_const 2).sub (hw A)).cexp.smul hA
