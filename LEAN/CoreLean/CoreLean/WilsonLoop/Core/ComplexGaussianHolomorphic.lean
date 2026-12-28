module

public import CoreLean.WilsonLoop.Core.GaussianConditioning

/-!
# The tilted complex Gaussian integral of a holomorphic family

Let the complex form `Q_x`, the functional `w_x` and the integrand `Φ_x` on a finite-dimensional
real space `E` be holomorphic in a parameter `x`, in an open set of a complex normed space of any
dimension.  If `Re Q_x ≥ q` and, locally uniformly in `x`, `|w_x| ≤ C` and
`‖Φ_x(A)‖ ≤ W e^{α‖A‖²/2}` with `α < q`, then the Gaussian integral
`∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dA` is holomorphic
(`ProbabilityTheory.differentiableOn_integral_cexp_neg_half_sub_smul`), and so is the tilted
integral `e^{-⟨w_x, Q_x⁻¹w_x⟩/2} ∫ e^{-w_x} Φ_x dν_{Q_x}`
(`ProbabilityTheory.complexGaussianTiltedIntegral`), the conditioned term of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:conditioned-term`; `lem:activity-term`, the
proof, the holomorphy of the terms).

`lem:complex-gaussian`(iii) (`DifferentiableOn.complexGaussianIntegral`) is the case of an integrand
which does not depend on the parameter; the integrands of the activities do, through the potentials
and the marked factors.

## Main statements

* `ProbabilityTheory.complexGaussianTiltedIntegral_eq_inv_smul`: the tilted integral is the quotient
  of the integral of `Φ` by that of the constant function `1`, which does not vanish
  (`ProbabilityTheory.integral_cexp_neg_half_sub_ne_zero`).
* `ProbabilityTheory.differentiableOn_complexGaussianTiltedIntegral`: the tilted integral is
  holomorphic.  By the quotient, neither the root of the determinant nor the inverse form has to be
  differentiated.

## References

* Core, `lem:activity-term`, `eq:conditioned-term`, `lem:complex-gaussian`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex ContinuousLinearMap Topology

noncomputable section

variable {X E V G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℂ G]
  (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] V) {U : Set X} {Q : X → E →L[ℝ] E →L[ℝ] ℂ}
  {w : X → E →L[ℝ] ℂ} {Φ : X → E → G} {q α : ℝ}

/-- The integral `∫ e^{-Q(A, A)/2 - w(A)} dA` does not vanish, for `Q ∈ 𝒬`: it is the inverse of the
root of `Q` times `e^{⟨w, Q⁻¹w⟩/2}`. -/
theorem ProbabilityTheory.integral_cexp_neg_half_sub_ne_zero {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (w : E →L[ℝ] ℂ) :
    ∫ A, cexp (-Q A A / 2 - w A) ∂μ ≠ 0 := by
  have hr := complexGaussianRoot_ne_zero μ hQ.2
  have := integral_cexp_smul_eq_inv_smul_complexGaussianIntegral μ hr fun A ↦ cexp (-w A)
  simp_rw [smul_eq_mul, ← Complex.exp_add, ← sub_eq_add_neg] at this
  rw [this, complexGaussianIntegral_cexp_neg μ hQ]
  exact mul_ne_zero (inv_ne_zero hr) (Complex.exp_ne_zero _)

/-- **The tilted integral is a quotient** (Core, `eq:conditioned-term`): for `Q ∈ 𝒬`,
`e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-w} Φ dν_Q` is the integral of `e^{-Q/2 - w} Φ` divided by that of
`e^{-Q/2 - w}`, against the Haar measure. -/
theorem ProbabilityTheory.complexGaussianTiltedIntegral_eq_inv_smul {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (w : E →L[ℝ] ℂ) (Φ : E → G) :
    complexGaussianTiltedIntegral μ Q w Φ = (∫ A, cexp (-Q A A / 2 - w A) ∂μ)⁻¹ •
      ∫ A, cexp (-Q A A / 2 - w A) • Φ A ∂μ := by
  rw [integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral μ hQ,
    inv_smul_smul₀ (integral_cexp_neg_half_sub_ne_zero μ hQ w)]

/-- **The tilted integral of a holomorphic family is holomorphic** (Core, `lem:activity-term`, the
proof, for the conditioned term of `eq:conditioned-term`): under the hypotheses of
`differentiableOn_integral_cexp_neg_half_sub_smul`, for symmetric forms,
`x ↦ e^{-⟨w_x, Q_x⁻¹w_x⟩/2} ∫ e^{-w_x} Φ_x dν_{Q_x}` is holomorphic on `U`. -/
theorem ProbabilityTheory.differentiableOn_complexGaussianTiltedIntegral (hU : IsOpen U)
    (hQ : ∀ A, DifferentiableOn ℂ (fun x ↦ Q x A A) U)
    (hw : ∀ A, DifferentiableOn ℂ (fun x ↦ w x A) U)
    (hΦ : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U) (hQs : ∀ x ∈ U, (Q x).IsSymmForm)
    (hq : 0 < q) (hαq : α < q)
    (hb : ∀ x ∈ U, ∃ C W, ∀ᶠ y in 𝓝[U] x, IsGaussianBounded μ e (Q y) (w y) (Φ y) q α C W) :
    DifferentiableOn ℂ (fun x ↦ complexGaussianTiltedIntegral μ (Q x) (w x) (Φ x)) U := by
  have hQ' : ∀ x ∈ U, Q x ∈ complexGaussianForms E := fun x hx ↦ ⟨hQs x hx, fun A hA ↦ by
    obtain ⟨C, W, h⟩ := hb x hx
    refine ((h.self_of_nhdsWithin hx).re_form_ge A).trans_lt' ?_
    have : 0 < ‖e A‖ := norm_pos_iff.2 (by simpa using hA)
    positivity⟩
  have h₁ : DifferentiableOn ℂ (fun x ↦ ∫ A, cexp (-Q x A A / 2 - w x A) ∂μ) U := by
    simpa using differentiableOn_integral_cexp_neg_half_sub_smul μ e hU hQ hw
      (Φ := fun _ _ ↦ (1 : ℂ)) (fun _ ↦ differentiableOn_const _) hq fun x hx ↦
        (hb x hx).imp fun _ ⟨_, h⟩ ↦ ⟨1, h.mono fun _ hy ↦ hy.one⟩
  exact ((h₁.fun_inv fun x hx ↦ integral_cexp_neg_half_sub_ne_zero μ (hQ' x hx) (w x)).fun_smul
    (differentiableOn_integral_cexp_neg_half_sub_smul μ e hU hQ hw hΦ hαq hb)).congr
      fun x hx ↦ complexGaussianTiltedIntegral_eq_inv_smul μ (hQ' x hx) (w x) (Φ x)
