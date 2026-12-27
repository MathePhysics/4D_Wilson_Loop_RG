module

public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormExp
public import CoreLean.WilsonLoop.ForMathlib.Probability.StdGaussianForm

/-!
# Integrability of `e^{c‖x‖²}`

On a finite-dimensional real space `e^{-c‖x‖²}` is integrable for every additive Haar measure if
`c > 0`, and `e^{c‖x‖²}` is integrable for the standard Gaussian measure if `c < 1/2`.  These are
the functions which dominate the Gaussian integrals of the Balaban Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:complex-gaussian`(iii) and `lem:activity-term`).

## Main statements

* `ProbabilityTheory.integrable_exp_neg_mul_norm_sq_comp`: `e^{-c‖L x‖²}` is integrable for an
  additive Haar measure, `L` an injective linear map to an inner product space, `c > 0`; the norm
  `‖L x‖` is a Euclidean norm on the space, which need not be its own.
* `ProbabilityTheory.integrable_exp_mul_norm_sq_stdGaussian`: `e^{c‖x‖²}` is integrable for the
  standard Gaussian measure, `c < 1/2`.  (Mathlib has Fernique's theorem, in which `c` is not
  explicit.)
-/

@[expose] public section

open MeasureTheory InnerProductSpace

namespace ProbabilityTheory

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : ℝ}

/-- `e^{-c‖L x‖²}` is integrable for every additive Haar measure, for `c > 0` and an injective
linear map `L` to an inner product space: it is the density of a positive definite form. -/
theorem integrable_exp_neg_mul_norm_sq_comp (μ : Measure E) [μ.IsAddHaarMeasure] {L : E →ₗ[ℝ] V}
    (hL : Function.Injective L) (hc : 0 < c) :
    Integrable (fun x ↦ Real.exp (-(c * ‖L x‖ ^ 2))) μ := by
  let N : QuadraticForm ℝ E := ((2 * c) • LinearMap.BilinMap.toQuadraticMap (innerₗ V)).comp L
  have hNx : ∀ x, -N x / 2 = -(c * ‖L x‖ ^ 2) := fun x ↦ by
    simp only [N, QuadraticMap.comp_apply, _root_.smul_apply, toQuadraticMap_innerₗ_apply,
      smul_eq_mul]
    ring
  have hN : N.PosDef := fun x hx ↦ by
    have : 0 < ‖L x‖ := norm_pos_iff.2 ((map_ne_zero_iff L hL).2 hx)
    have := hNx x
    nlinarith [mul_pos hc (pow_pos ‹0 < ‖L x‖› 2)]
  simpa only [hNx] using integrable_exp_neg_half_of_posDef hN μ

/-- **`e^{c‖x‖²}` is integrable for the standard Gaussian measure if `c < 1/2`**: it is the case of
the form `‖x‖²` in `integrable_exp_half_gaussianOfForm`. -/
theorem integrable_exp_mul_norm_sq_stdGaussian [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (hc : c < 1 / 2) :
    Integrable (fun x ↦ Real.exp (c * ‖x‖ ^ 2)) (stdGaussian V) := by
  rw [stdGaussian_eq_gaussianOfForm]
  refine (integrable_exp_half_gaussianOfForm (posDef_toQuadraticMap_innerₗ V)
    (K := (2 * c) • LinearMap.BilinMap.toQuadraticMap (innerₗ V)) (θ := 2 * c) (by linarith)
    fun x ↦ le_rfl).congr (.of_forall fun x ↦ ?_)
  simp [mul_assoc]

end ProbabilityTheory
