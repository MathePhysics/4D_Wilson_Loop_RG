module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MeasurableParam
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

@[expose] public section

/-!
# Holomorphy of parametric integrals

Let `F : E → α → V` be a family of functions on a measure space, holomorphic in the parameter
`z ∈ E`, a finite-dimensional complex space, and dominated by an integrable function locally
uniformly in the parameter.  Then `z ↦ ∫ F z x dμ(x)` is holomorphic, and its derivative is the
integral of the derivatives.  No bound on the derivatives is asked: the Cauchy estimate of order
one (`norm_fderiv_le_of_forall_mem_ball_norm_le`) bounds `‖D_z F(z, x)‖` by `bound x / R` on a
ball of radius `R` about the point, and Mathlib's differentiation under the integral sign
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`) applies.  The derivatives are measurable in `x`
as limits of difference quotients (`aestronglyMeasurable_fderiv_of_eventually`), which is where
the finite dimension of `E` enters.

In [WL] this is the holomorphy of the insertions made at the large-field step, which are
integrals over the fields and must be holomorphic in the outer fields and the configuration
(`prop:old-regions`(iii), (iv); Core `C-thm:fluctuation-integral`(ii)); there the measure depends
on the parameter as well, through the potentials and the mean, and its density goes into `F`.

## Main results

* `hasFDerivAt_integral_of_dominated_of_differentiableOn`: the derivative of the integral at a
  point is the integral of the derivatives, for `F` holomorphic and dominated near the point.
* `differentiableOn_integral_of_dominated`: the integral is holomorphic on an open set on which
  `F` is holomorphic and locally dominated.
* `analyticOnNhd_integral_of_dominated`: it is analytic there
  (`DifferentiableOn.analyticOnNhd_of_finiteDimensional`).
-/

open MeasureTheory Filter Metric Set Topology

variable {E V α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace α] {μ : Measure α}
  {F : E → α → V} {z₀ : E} {s U : Set E} {bound : α → ℝ}

/-- **Differentiation under the integral sign of a holomorphic family** (the holomorphic case
of `hasFDerivAt_integral_of_dominated_of_fderiv_le`): if `F z` is almost everywhere strongly
measurable for `z` near `z₀`, and for almost every `x` the map `z ↦ F z x` is holomorphic on a
neighbourhood `s` of `z₀` and bounded there by `bound x`, with `bound` integrable, then the
derivatives `D_z F(z₀, x)` are integrable and `z ↦ ∫ F z x dμ` has the derivative
`∫ D_z F(z₀, x) dμ` at `z₀`.  The derivatives are dominated by `bound x / R` on the ball of radius
`R` about `z₀` for `ball z₀ (2R) ⊆ s`, by the Cauchy estimate of order one. -/
theorem hasFDerivAt_integral_of_dominated_of_differentiableOn (hs : s ∈ 𝓝 z₀)
    (hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ z ∈ s, ‖F z x‖ ≤ bound x) (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (F · x) s) :
    Integrable (fun x ↦ fderiv ℂ (F · x) z₀) μ ∧
      HasFDerivAt (fun z ↦ ∫ x, F z x ∂μ) (∫ x, fderiv ℂ (F · x) z₀ ∂μ) z₀ := by
  obtain ⟨ε, ε_pos, hε⟩ := Metric.mem_nhds_iff.1 hs
  have hR : 0 < ε / 2 := half_pos ε_pos
  have hsub : ∀ w ∈ ball z₀ (ε / 2), ball w (ε / 2) ⊆ s := fun w hw ↦
    (ball_subset_ball' (by rw [mem_ball] at hw; linarith)).trans hε
  have h_diff' : ∀ᵐ x ∂μ, ∀ w ∈ ball z₀ (ε / 2), HasFDerivAt (F · x) (fderiv ℂ (F · x) w) w :=
    h_diff.mono fun x hx w hw ↦
      (hx.differentiableAt (mem_of_superset (ball_mem_nhds w hR) (hsub w hw))).hasFDerivAt
  have hF'_meas : AEStronglyMeasurable (fun x ↦ fderiv ℂ (F · x) z₀) μ :=
    aestronglyMeasurable_fderiv_of_eventually (f := fun x z ↦ F z x) hF_meas
      (h_diff'.mono fun x hx ↦ (hx z₀ (mem_ball_self hR)).differentiableAt)
  have h_bound' : ∀ᵐ x ∂μ, ∀ w ∈ ball z₀ (ε / 2), ‖fderiv ℂ (F · x) w‖ ≤ bound x / (ε / 2) :=
    (h_diff.and h_bound).mono fun x hx w hw ↦ norm_fderiv_le_of_forall_mem_ball_norm_le hR
      (hx.1.mono (hsub w hw)) fun y hy ↦ hx.2 y (hsub w hw hy)
  have hF_int : Integrable (F z₀) μ := bound_integrable.mono' hF_meas.self_of_nhds
    (h_bound.mono fun x hx ↦ hx z₀ (mem_of_mem_nhds hs))
  exact ⟨(bound_integrable.div_const _).mono' hF'_meas
      (h_bound'.mono fun x hx ↦ hx z₀ (mem_ball_self hR)),
    hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z₀ hR) hF_meas hF_int hF'_meas
      h_bound' (bound_integrable.div_const _) h_diff'⟩

/-- **A locally dominated holomorphic family has a holomorphic integral**: if `F z` is almost
everywhere strongly measurable for `z ∈ U`, `U` open, `z ↦ F z x` is holomorphic on `U` for almost
every `x`, and every point of `U` has a neighbourhood on which `‖F z x‖ ≤ bound x` with `bound`
integrable, then `z ↦ ∫ F z x dμ` is holomorphic on `U`
(`hasFDerivAt_integral_of_dominated_of_differentiableOn`). -/
theorem differentiableOn_integral_of_dominated (hU : IsOpen U)
    (hF_meas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F w x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (F · x) U) :
    DifferentiableOn ℂ (fun z ↦ ∫ x, F z x ∂μ) U := fun z hz ↦ by
  obtain ⟨s, hs, g, hg, hgF⟩ := h_bound z hz
  exact (hasFDerivAt_integral_of_dominated_of_differentiableOn (inter_mem hs (hU.mem_nhds hz))
    (eventually_of_mem (hU.mem_nhds hz) hF_meas) (hgF.mono fun x hx w hw ↦ hx w hw.1) hg
    (h_diff.mono fun x hx ↦ hx.mono inter_subset_right)).2.differentiableAt.differentiableWithinAt

/-- **A locally dominated holomorphic family has an analytic integral**: under the hypotheses of
`differentiableOn_integral_of_dominated`, `z ↦ ∫ F z x dμ` is analytic on `U`
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`). -/
theorem analyticOnNhd_integral_of_dominated [CompleteSpace V] (hU : IsOpen U)
    (hF_meas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F w x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (F · x) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, F z x ∂μ) U :=
  (differentiableOn_integral_of_dominated hU hF_meas h_bound
    h_diff).analyticOnNhd_of_finiteDimensional hU
