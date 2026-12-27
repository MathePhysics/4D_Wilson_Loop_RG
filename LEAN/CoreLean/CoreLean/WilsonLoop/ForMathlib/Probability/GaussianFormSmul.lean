module

public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Scalar multiplication of a Gaussian measure given by a quadratic form

For the physical variable `a = g • A` of Core `prop:coupling-continuity`, the form of the
Gaussian changes from `Q` to `(g ^ 2)⁻¹ • Q`. The change of variables also scales the integral
normalising the density by the same Jacobian, so no scalar factor remains in the measure.

## Main statements

* `ProbabilityTheory.map_smul_gaussianOfForm` gives the image measure for any nonzero real scalar.
* `ProbabilityTheory.integral_comp_smul_gaussianOfForm` gives the corresponding integral formula.

## Implementation notes

The change of variables is a special case of `ProbabilityTheory.map_gaussianOfForm` for a
continuous linear equivalence. It applies even when the density has infinite integral, in
which case `gaussianOfForm` is zero.

## References

* Core `def:unit-form`(iii) and the proof of `prop:coupling-continuity`, physical variables.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Multiplication by `c ≠ 0` sends the Gaussian of `Q` to that of `c⁻² Q`
(Core `prop:coupling-continuity`). This holds for every quadratic form. -/
theorem map_smul_gaussianOfForm (Q : QuadraticForm ℝ E) {c : ℝ} (hc : c ≠ 0) :
    (gaussianOfForm Q).map (fun x ↦ c • x) = gaussianOfForm ((c ^ 2)⁻¹ • Q) := by
  let e := (LinearEquiv.smulOfNeZero ℝ E c hc).toContinuousLinearEquiv
  refine (map_gaussianOfForm Q e).trans (congrArg gaussianOfForm ?_)
  ext x
  change Q (c⁻¹ • x) = (c ^ 2)⁻¹ • Q x
  rw [Q.map_smul, ← sq, inv_pow]

/-- Change of variables under the Gaussian of a quadratic form (Core
`prop:coupling-continuity`). Scalar multiplication is a measurable embedding, so this
formula needs no measurability or integrability hypothesis on `f`. -/
theorem integral_comp_smul_gaussianOfForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : QuadraticForm ℝ E) {c : ℝ} (hc : c ≠ 0) (f : E → F) :
    ∫ x, f (c • x) ∂gaussianOfForm Q = ∫ y, f y ∂gaussianOfForm ((c ^ 2)⁻¹ • Q) := by
  rw [← map_smul_gaussianOfForm Q hc, (measurableEmbedding_const_smul₀ hc).integral_map]

end ProbabilityTheory
