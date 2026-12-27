module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MeasurableParam
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

/-!
# Holomorphy of parametric integrals

Let `F : E → α → V` be a family of functions on a measure space, holomorphic in the parameter
`z ∈ E`, a complex normed space, and dominated by an integrable function locally uniformly in the
parameter.  Then `z ↦ ∫ F z x dμ(x)` is holomorphic, and its derivative is the integral of the
derivatives.  No bound on the derivatives is asked: the Cauchy estimate of order
one (`norm_fderiv_le_of_forall_mem_ball_norm_le`) bounds `‖D_z F(z, x)‖` by `bound x / R` on a
ball of radius `R` about the point, and Mathlib's differentiation under the integral sign
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`) applies.  The derivatives are measurable in `x`
as limits of difference quotients (`aestronglyMeasurable_fderiv_of_eventually`), for `E` of finite
dimension.

If `E` has infinite dimension, the derivatives `D_z F(z₀, x)` need not be measurable in `x` as maps
to `E →L[ℂ] V`, but their values at each vector are.  The integrals of these values are a
continuous linear map, and it is the derivative, by the estimate
`‖F(z₀ + h, x) - F(z₀, x) - D_z F(z₀, x) h‖ ≤ bound x ‖h‖² / R²`, which follows from the Cauchy
estimate for the derivative (`lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le`).

In [WL] this is the holomorphy of the insertions made at the large-field step, which are
integrals over the fields and must be holomorphic in the outer fields and the configuration
(`prop:old-regions`(iii), (iv); Core `C-thm:fluctuation-integral`(ii)); there the measure depends
on the parameter as well, through the potentials and the mean, and its density goes into `F`.

## Main results

* `hasFDerivAt_integral_of_dominated_of_differentiableOn`: the derivative of the integral at a
  point is the integral of the derivatives, for `F` holomorphic and dominated near the point.
* `exists_hasFDerivAt_integral_of_dominated_of_differentiableOn`: the same for `E` of any
  dimension, with the derivative given by its values `∫ D_z F(z₀, x) v dμ`.
* `norm_image_add_sub_sub_fderiv_le_of_ball`: the remainder of order two of a bounded holomorphic
  map, `‖g(x + h) - g(x) - Dg(x) h‖ ≤ M ‖h‖² / R²`.
* `differentiableOn_integral_of_dominated`: the integral is holomorphic on an open set on which
  `F` is holomorphic and locally dominated, for `E` of any dimension.
* `analyticOnNhd_integral_of_dominated`: it is analytic there
  (`DifferentiableOn.analyticOnNhd_of_finiteDimensional`).
-/

@[expose] public section

open MeasureTheory Filter Metric Set Topology

variable {E V α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace α] {μ : Measure α}
  {F : E → α → V} {z₀ : E} {s U : Set E} {bound : α → ℝ}

/-- **The values of the derivatives of an almost everywhere strongly measurable family of maps at a
point are almost everywhere strongly measurable**, for parameters in a complex normed space of any
dimension: `D_z F(z₀, x) v` is the derivative at `0` of the restriction of `F(·, x)` to the line
`t ↦ z₀ + t v` (`aestronglyMeasurable_fderiv_of_eventually` for the parameter `t ∈ ℂ`). -/
theorem aestronglyMeasurable_fderiv_apply (hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℂ (F · x) z₀) (v : E) :
    AEStronglyMeasurable (fun x ↦ fderiv ℂ (F · x) z₀ v) μ := by
  have hline : ∀ᵐ x ∂μ, HasFDerivAt (fun t : ℂ ↦ F (z₀ + t • v) x)
      ((fderiv ℂ (F · x) z₀).comp (ContinuousLinearMap.toSpanSingleton ℂ v)) 0 :=
    hd.mono fun x hx ↦ by
      have h1 : HasFDerivAt (fun t : ℂ ↦ z₀ + t • v) (ContinuousLinearMap.toSpanSingleton ℂ v) 0 :=
        (ContinuousLinearMap.toSpanSingleton ℂ v).hasFDerivAt.const_add z₀
      exact HasFDerivAt.comp (0 : ℂ) (g := (F · x)) (by simpa using hx.hasFDerivAt) h1
  have ht : Tendsto (fun t : ℂ ↦ z₀ + t • v) (𝓝 0) (𝓝 z₀) := by
    have : Continuous fun t : ℂ ↦ z₀ + t • v := by fun_prop
    simpa using this.tendsto 0
  have h := aestronglyMeasurable_fderiv_of_eventually (μ := μ) (x₀ := (0 : ℂ))
    (f := fun x (t : ℂ) ↦ F (z₀ + t • v) x) (ht.eventually hF_meas)
    (hline.mono fun x hx ↦ hx.differentiableAt)
  refine (h.apply_continuousLinearMap (1 : ℂ)).congr (hline.mono fun x hx ↦ ?_)
  simp [hx.fderiv]

/-- **The remainder of order two of a bounded holomorphic map**: for `g` holomorphic with
`‖g‖ ≤ M` on the ball of radius `3R` about `x` and `‖h‖ < R`,
`‖g(x + h) - g(x) - Dg(x) h‖ ≤ M ‖h‖² / R²`, `Dg` being `M/R²`-Lipschitz on the ball of radius `R`
(`lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le`).  `norm_image_add_sub_sub_fderiv_le` is the
estimate for maps of class `C²` with a bound of the second derivative. -/
theorem norm_image_add_sub_sub_fderiv_le_of_ball {g : E → V} {x h : E} {R M : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball x (3 * R))) (hM : ∀ y ∈ ball x (3 * R), ‖g y‖ ≤ M)
    (hh : ‖h‖ < R) : ‖g (x + h) - g x - fderiv ℂ g x h‖ ≤ M / R ^ 2 * ‖h‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self (by positivity)))
  have hlip := lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le hR hg hM
  have hsub : closedBall x ‖h‖ ⊆ ball x R := closedBall_subset_ball hh
  have hd : ∀ y ∈ closedBall x ‖h‖,
      HasFDerivWithinAt g (fderiv ℂ g y) (closedBall x ‖h‖) y := fun y hy ↦
    (hg.differentiableAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by linarith) (hsub hy)))).hasFDerivAt.hasFDerivWithinAt
  have hmv := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := fderiv ℂ g x) (C := M / R ^ 2 * ‖h‖) (y := x + h) hd (fun y hy ↦ ?_)
    (mem_closedBall_self (norm_nonneg h)) (by simp)
  · rw [add_sub_cancel_left] at hmv
    exact hmv.trans_eq (by ring)
  · have h1 := hlip.norm_sub_le (hsub hy) (mem_ball_self hR)
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rwa [← dist_eq_norm, ← mem_closedBall]

/-- **Differentiation under the integral sign of a holomorphic family** (the holomorphic case
of `hasFDerivAt_integral_of_dominated_of_fderiv_le`): if `F z` is almost everywhere strongly
measurable for `z` near `z₀`, and for almost every `x` the map `z ↦ F z x` is holomorphic on a
neighbourhood `s` of `z₀` and bounded there by `bound x`, with `bound` integrable, then the
derivatives `D_z F(z₀, x)` are integrable and `z ↦ ∫ F z x dμ` has the derivative
`∫ D_z F(z₀, x) dμ` at `z₀`.  The derivatives are dominated by `bound x / R` on the ball of radius
`R` about `z₀` for `ball z₀ (2R) ⊆ s`, by the Cauchy estimate of order one. -/
theorem hasFDerivAt_integral_of_dominated_of_differentiableOn [FiniteDimensional ℂ E]
    (hs : s ∈ 𝓝 z₀)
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

/-- **Differentiation under the integral sign of a holomorphic family**, with parameters in a
complex normed space `E` of any dimension: under the hypotheses of
`hasFDerivAt_integral_of_dominated_of_differentiableOn`, `z ↦ ∫ F z x dμ` has a derivative at `z₀`,
whose value at `v` is `∫ D_z F(z₀, x) v dμ`. -/
theorem exists_hasFDerivAt_integral_of_dominated_of_differentiableOn (hs : s ∈ 𝓝 z₀)
    (hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ z ∈ s, ‖F z x‖ ≤ bound x) (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (F · x) s) :
    ∃ L : E →L[ℂ] V, (∀ v, L v = ∫ x, fderiv ℂ (F · x) z₀ v ∂μ) ∧
      HasFDerivAt (fun z ↦ ∫ x, F z x ∂μ) L z₀ := by
  obtain ⟨ε, ε_pos, hε⟩ := Metric.mem_nhds_iff.1 hs
  set R := ε / 3
  have hR : 0 < R := by positivity
  have h3 : ball z₀ (3 * R) ⊆ s := by rwa [show 3 * R = ε by ring]
  set D : α → E →L[ℂ] V := fun x ↦ fderiv ℂ (F · x) z₀
  have hD : ∀ᵐ x ∂μ, HasFDerivAt (F · x) (D x) z₀ :=
    h_diff.mono fun x hx ↦ (hx.differentiableAt hs).hasFDerivAt
  have hDb : ∀ᵐ x ∂μ, ‖D x‖ ≤ bound x / (3 * R) := (h_diff.and h_bound).mono fun x hx ↦
    norm_fderiv_le_of_forall_mem_ball_norm_le (by positivity) (hx.1.mono h3)
      fun y hy ↦ hx.2 y (h3 hy)
  have hDm : ∀ v, AEStronglyMeasurable (fun x ↦ D x v) μ := aestronglyMeasurable_fderiv_apply
    hF_meas (hD.mono fun x hx ↦ hx.differentiableAt)
  have hDi : ∀ v, Integrable (fun x ↦ D x v) μ := fun v ↦
    ((bound_integrable.div_const (3 * R)).mul_const ‖v‖).mono' (hDm v)
      (hDb.mono fun x hx ↦ (D x).le_of_opNorm_le hx v)
  let L : E →L[ℂ] V := LinearMap.mkContinuous
    { toFun v := ∫ x, D x v ∂μ
      map_add' v w := by simp_rw [map_add]; exact integral_add (hDi v) (hDi w)
      map_smul' c v := by simp_rw [map_smul]; exact integral_smul c _ }
    (∫ x, bound x / (3 * R) ∂μ) fun v ↦ by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le ((bound_integrable.div_const (3 * R)).mul_const ‖v‖)
        (hDb.mono fun x hx ↦ (D x).le_of_opNorm_le hx v)
  refine ⟨L, fun v ↦ rfl, ?_⟩
  have hrem : ∀ᵐ x ∂μ, ∀ h ∈ ball (0 : E) R,
      ‖F (z₀ + h) x - F z₀ x - D x h‖ ≤ bound x / R ^ 2 * ‖h‖ ^ 2 :=
    (h_diff.and h_bound).mono fun x hx h hh ↦ norm_image_add_sub_sub_fderiv_le_of_ball
      hR (hx.1.mono h3) (fun y hy ↦ hx.2 y (h3 hy)) (mem_ball_zero_iff.1 hh)
  have hFi : ∀ z ∈ s, AEStronglyMeasurable (F z) μ → Integrable (F z) μ := fun z hz hm ↦
    bound_integrable.mono' hm (h_bound.mono fun x hx ↦ hx z hz)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : E ↦ ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (∫ x, bound x / R ^ 2 ∂μ) ?_
  have ht : Tendsto (fun h : E ↦ z₀ + h) (𝓝 0) (𝓝 z₀) := by
    simpa using (continuous_const_add z₀).tendsto 0
  filter_upwards [ball_mem_nhds (0 : E) hR, ht.eventually hF_meas, ht.eventually hs] with h hh hm hz
  have e : (∫ x, F (z₀ + h) x ∂μ) - (∫ x, F z₀ x ∂μ) - L h =
      ∫ x, (F (z₀ + h) x - F z₀ x - D x h) ∂μ := by
    have h1 := hFi _ hz hm
    have h2 := hFi z₀ (mem_of_mem_nhds hs) hF_meas.self_of_nhds
    have h3 := integral_sub (f := fun x ↦ F (z₀ + h) x - F z₀ x) (h1.sub h2) (hDi h)
    rw [h3, integral_sub h1 h2]
    rfl
  rw [e, norm_pow, norm_norm, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((bound_integrable.div_const _).mul_const _)
    (hrem.mono fun x hx ↦ hx h hh)

/-- **A locally dominated holomorphic family has a holomorphic integral**: if `F z` is almost
everywhere strongly measurable for `z ∈ U`, `U` open, `z ↦ F z x` is holomorphic on `U` for almost
every `x`, and every point of `U` has a neighbourhood on which `‖F z x‖ ≤ bound x` with `bound`
integrable, then `z ↦ ∫ F z x dμ` is holomorphic on `U`
(`exists_hasFDerivAt_integral_of_dominated_of_differentiableOn`); `E` may have infinite
dimension. -/
theorem differentiableOn_integral_of_dominated (hU : IsOpen U)
    (hF_meas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F w x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (F · x) U) :
    DifferentiableOn ℂ (fun z ↦ ∫ x, F z x ∂μ) U := fun z hz ↦ by
  obtain ⟨s, hs, g, hg, hgF⟩ := h_bound z hz
  obtain ⟨L, -, hL⟩ := exists_hasFDerivAt_integral_of_dominated_of_differentiableOn
    (inter_mem hs (hU.mem_nhds hz)) (eventually_of_mem (hU.mem_nhds hz) hF_meas)
    (hgF.mono fun x hx w hw ↦ hx w hw.1) hg (h_diff.mono fun x hx ↦ hx.mono inter_subset_right)
  exact hL.differentiableAt.differentiableWithinAt

/-- **A locally dominated holomorphic family has an analytic integral**: under the hypotheses of
`differentiableOn_integral_of_dominated`, `z ↦ ∫ F z x dμ` is analytic on `U`
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`). -/
theorem analyticOnNhd_integral_of_dominated [FiniteDimensional ℂ E] [CompleteSpace V]
    (hU : IsOpen U)
    (hF_meas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F w x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (F · x) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, F z x ∂μ) U :=
  (differentiableOn_integral_of_dominated hU hF_meas h_bound
    h_diff).analyticOnNhd_of_finiteDimensional hU
