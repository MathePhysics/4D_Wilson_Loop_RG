module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ParametricIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Domination

/-!
# Gaussian integrals of holomorphic families

Let the complex form `Q_x`, the functional `w_x` and the integrand `Φ_x` on a finite-dimensional
real space `E` be holomorphic in a parameter `x`, in an open set of a complex normed space of any
dimension.  If `Re Q_x ≥ q‖·‖²` and, locally uniformly in `x`, `|w_x(A)| ≤ C‖A‖` and
`‖Φ_x(A)‖ ≤ W e^{α‖A‖²/2}` with `α < q`, then `∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dμ(A)` is
holomorphic.  In the Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) this gives
`lem:complex-gaussian`(iii) (`ProbabilityTheory.differentiableAt_complexGaussianIntegral`), where
the parameter is the pair `(Q, w)`, and the holomorphy of the conditioned terms of
`lem:activity-term` (`ProbabilityTheory.differentiableOn_complexGaussianTiltedIntegral`), where the
integrand depends on the parameter as well.

## Main statements

* `ProbabilityTheory.differentiableOn_integral_cexp_neg_half_sub_smul`: the integral is holomorphic.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

variable {X E V G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℂ G] {U : Set X} {q α : ℝ}

/-- **A Gaussian integral of a holomorphic family is holomorphic**:
`x ↦ ∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dμ(A)` on an open set `U` on which `Q_x`, `w_x` and `Φ_x`
are holomorphic at every `A`, with the bounds `IsGaussianBounded`, `α < q`, locally uniform in `C`
and `W`. -/
theorem ProbabilityTheory.differentiableOn_integral_cexp_neg_half_sub_smul [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] V)
    {Q : X → E →L[ℝ] E →L[ℝ] ℂ} {w : X → E →L[ℝ] ℂ} {Φ : X → E → G} (hU : IsOpen U)
    (hQ : ∀ A, DifferentiableOn ℂ (fun x ↦ Q x A A) U)
    (hw : ∀ A, DifferentiableOn ℂ (fun x ↦ w x A) U)
    (hΦ : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U) (hαq : α < q)
    (hb : ∀ x ∈ U, ∃ C W, ∀ᶠ y in 𝓝[U] x, IsGaussianBounded μ e (Q y) (w y) (Φ y) q α C W) :
    DifferentiableOn ℂ (fun x ↦ ∫ A, Complex.exp (-Q x A A / 2 - w x A) • Φ x A ∂μ) U := by
  refine differentiableOn_integral_of_dominated hU (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (.of_forall fun A ↦ ?_)
  · obtain ⟨C, W, h⟩ := hb x hx
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul
      (h.self_of_nhdsWithin hx).aestronglyMeasurable
  · obtain ⟨C, W, h⟩ := hb x hx
    rw [hU.nhdsWithin_eq hx] at h
    exact ⟨_, h, _, integrable_gaussianDominator μ e hαq C W,
      .of_forall fun A y hy ↦ hy.norm_cexp_smul_le hαq A⟩
  · have h : DifferentiableOn ℂ (fun x ↦ -Q x A A / 2) U := by
      simpa only [div_eq_inv_mul] using (hQ A).fun_neg.const_mul (2⁻¹ : ℂ)
    exact (h.fun_sub (hw A)).cexp.fun_smul (hΦ A)
