module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.NormSq
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity

/-!
# The Gaussian `e^{-b ∑ i, ‖v i‖²}` on a finite power of an inner product space

The Lebesgue measure of `ι → V` is the product measure, while its norm is the supremum norm; the
Gaussian of the sum of the squares is the product of the Gaussians of the factors.

## Main statements

* `GaussianFourier.lintegral_ofReal_rexp_neg_mul_sum_sq_norm`:
  `∫⁻ e^{-b ∑ i, ‖v i‖²} dv = √(π/b)^{dim V · #ι}`.

## Implementation notes

A Mathlib candidate, next to `GaussianFourier.integral_rexp_neg_mul_sq_norm`.
-/

@[expose] public section

open MeasureTheory

namespace GaussianFourier

/-- **The lower integral of the Gaussian on a finite power**:
`∫⁻ e^{-b ∑ i, ‖v i‖²} dv = √(π/b)^{dim V · #ι}` for `b > 0`. -/
theorem lintegral_ofReal_rexp_neg_mul_sum_sq_norm {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {b : ℝ}
    (hb : 0 < b) :
    ∫⁻ v : ι → V, ENNReal.ofReal (Real.exp (-b * ∑ i, ‖v i‖ ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / b) ^ (Module.finrank ℝ V * Fintype.card ι)) := by
  have h (v : ι → V) : ENNReal.ofReal (Real.exp (-b * ∑ i, ‖v i‖ ^ 2)) =
      ∏ i, ENNReal.ofReal (Real.exp (-b * ‖v i‖ ^ 2)) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  simp_rw [h]
  rw [volume_pi, lintegral_fintype_prod_eq_prod
    (f := fun _ v ↦ ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) fun _ ↦ by fun_prop]
  rw [lintegral_ofReal_rexp_neg_mul_sq_norm hb, Finset.prod_const, Finset.card_univ,
    ← ENNReal.ofReal_pow (by positivity), pow_mul]

end GaussianFourier
