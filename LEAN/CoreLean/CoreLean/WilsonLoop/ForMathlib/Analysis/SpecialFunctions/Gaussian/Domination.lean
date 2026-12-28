module

public import CoreLean.WilsonLoop.ForMathlib.Probability.ExpNormSq

/-!
# The dominating function of a Gaussian integral

The integrand `e^{-Q(A, A)/2 - w(A)} Φ(A)` of a Gaussian integral with a complex form `Q`, a
functional `w` and an integrand `Φ` on a finite-dimensional real space is dominated by an integrable
function which depends only on the numbers `q > α`, `C`, `W` with `Re Q ≥ q‖·‖²`, `|w(A)| ≤ C‖A‖`
and `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`.  A family with these bounds is therefore subject to the theorems on
dominated integrals: `Holomorphic.lean` and `ParametricIntegral.lean` in this folder.

## Main definitions

* `ProbabilityTheory.IsGaussianBounded μ e Q w Φ q α C W`: these bounds, in the Euclidean norm
  `‖e A‖`, and the measurability of `Φ`.

## Main statements

* `ProbabilityTheory.IsGaussianBounded.norm_cexp_smul_le`: the domination.
* `ProbabilityTheory.integrable_gaussianDominator`: the dominating function is integrable.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G]

/-- **The bounds of a Gaussian integral** `∫ e^{-Q(A, A)/2 - w(A)} Φ(A) dμ(A)`: `Re Q ≥ q`,
`|w| ≤ C` and `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}` in the Euclidean norm `‖e A‖`, and `Φ` is measurable
up to a null set. -/
structure IsGaussianBounded (μ : Measure E) (e : E ≃L[ℝ] V) (Q : E →L[ℝ] E →L[ℝ] ℂ) (w : E →L[ℝ] ℂ)
    (Φ : E → G) (q α C W : ℝ) : Prop where
  /-- `Re Q ≥ q`. -/
  re_form_ge : ∀ A, q * ‖e A‖ ^ 2 ≤ (Q A A).re
  /-- `|w| ≤ C`. -/
  norm_functional_le : ∀ A, ‖w A‖ ≤ C * ‖e A‖
  /-- The integrand is measurable up to a null set. -/
  aestronglyMeasurable : AEStronglyMeasurable Φ μ
  /-- `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`. -/
  norm_integrand_le : ∀ A, ‖Φ A‖ ≤ W * Real.exp (α * ‖e A‖ ^ 2 / 2)

namespace IsGaussianBounded

variable {μ : Measure E} {e : E ≃L[ℝ] V} {Q : E →L[ℝ] E →L[ℝ] ℂ} {w : E →L[ℝ] ℂ} {Φ : E → G}
  {q α C W : ℝ}

/-- The constant integrand `1` has the bounds with `α = 0` and `W = 1`. -/
theorem one (h : IsGaussianBounded μ e Q w Φ q α C W) :
    IsGaussianBounded μ e Q w (fun _ ↦ (1 : ℂ)) q 0 C 1 where
  re_form_ge := h.re_form_ge
  norm_functional_le := h.norm_functional_le
  aestronglyMeasurable := aestronglyMeasurable_const
  norm_integrand_le _ := by simp

/-- **The dominating function of a Gaussian integral**: for `α < q` the integrand
`e^{-Q(A, A)/2 - w(A)} Φ(A)` is at most `W e^{C²/(q - α)} e^{-(q - α)‖A‖²/4}`; the linear term is
absorbed by `C r ≤ (q - α) r²/4 + C²/(q - α)`. -/
theorem norm_cexp_smul_le [NormedSpace ℂ G] (h : IsGaussianBounded μ e Q w Φ q α C W)
    (hαq : α < q) (A : E) :
    ‖Complex.exp (-Q A A / 2 - w A) • Φ A‖ ≤
      W * Real.exp (C ^ 2 / (q - α)) * Real.exp (-((q - α) / 4 * ‖e A‖ ^ 2)) := by
  have hW : 0 ≤ W := by simpa using (norm_nonneg _).trans (h.norm_integrand_le 0)
  have hp : 0 < q - α := sub_pos.2 hαq
  rw [norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (h.norm_integrand_le A) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hW
  have h1 : (-Q A A / 2 - w A).re = -(Q A A).re / 2 - (w A).re := by simp
  have h2 : -(w A).re ≤ C * ‖e A‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (h.norm_functional_le A))
  have h3 : C * ‖e A‖ ≤ (q - α) / 4 * ‖e A‖ ^ 2 + C ^ 2 / (q - α) := by
    rw [← sub_nonneg]
    have : (q - α) / 4 * ‖e A‖ ^ 2 + C ^ 2 / (q - α) - C * ‖e A‖ =
        ((q - α) * ‖e A‖ - 2 * C) ^ 2 / (4 * (q - α)) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [h1]
  linarith [h.re_form_ge A]

end IsGaussianBounded

/-- The dominating function of `IsGaussianBounded.norm_cexp_smul_le` is integrable. -/
theorem integrable_gaussianDominator [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] V) {q α : ℝ} (hαq : α < q) (C W : ℝ) :
    Integrable (fun A ↦ W * Real.exp (C ^ 2 / (q - α)) *
      Real.exp (-((q - α) / 4 * ‖e A‖ ^ 2))) μ :=
  (integrable_exp_neg_mul_norm_sq_comp μ (L := e.toLinearEquiv.toLinearMap) e.injective
    (by linarith : 0 < (q - α) / 4)).const_mul _

end ProbabilityTheory
