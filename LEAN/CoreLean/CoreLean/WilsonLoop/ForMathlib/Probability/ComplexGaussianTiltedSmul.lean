module

public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianTilted

/-!
# Real dilations of a tilted complex Gaussian integral

## Main statements

* `ProbabilityTheory.complexGaussianTiltedIntegral_dilation` makes the substitution
  `A = x⁻¹ • A'` in the normalised integral for any nonzero real `x`.
* `ContinuousLinearMap.complexDualMap_real_smul` gives the effect on the contribution of
  a complex mean to the tilt.

## Implementation notes

The image of Haar measure under the dilation is again Haar. Its normalising constant
cancels, so the change of variables holds for the total integral even off the domain
of positive real part.

## References

* Supplement, `def:interpolated-data` and the change of variables following it.
* Core, `eq:conditioned-term`, `def:data-mean`(ii).
-/

@[expose] public section

open MeasureTheory ContinuousLinearMap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real scaling of the form scales its complex extension by the same factor
(Supplement, `def:interpolated-data`, version with a mean). -/
theorem ContinuousLinearMap.complexDualMap_real_smul (Q : E →L[ℝ] E →L[ℝ] ℂ) (c : ℝ) :
    (c • Q).complexDualMap = c • Q.complexDualMap := by
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun A ↦ ?_
  simp only [complexDualMap_apply, smul_apply, mul_smul_comm, smul_add]

/-- Substitution `A = x⁻¹ • A'` in the tilted Gaussian integral (Supplement,
`def:interpolated-data`). The identity holds for every nonzero real scale and
every complex form, with no integrability hypothesis. -/
theorem ProbabilityTheory.complexGaussianTiltedIntegral_dilation [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (μ : Measure E) [μ.IsAddHaarMeasure] {x : ℝ} (hx : x ≠ 0)
    (Q : E →L[ℝ] E →L[ℝ] ℂ) (v : E →L[ℝ] ℂ) (Φ : E → G) :
    complexGaussianTiltedIntegral μ (x⁻¹ ^ 2 • Q) (x⁻¹ • v) (fun A ↦ Φ (x⁻¹ • A)) =
      complexGaussianTiltedIntegral μ Q v Φ := by
  let e := (LinearEquiv.smulOfNeZero ℝ E x⁻¹ (inv_ne_zero hx)).toContinuousLinearEquiv
  have := e.isAddHaarMeasure_map μ
  rw [← complexGaussianTiltedIntegral_addHaar_eq (μ.map e) μ Q,
    complexGaussianTiltedIntegral_map_equiv]
  congr 1
  · refine ContinuousLinearMap.ext fun A ↦ ContinuousLinearMap.ext fun B ↦ ?_
    change x⁻¹ ^ 2 • Q A B = Q (x⁻¹ • A) (x⁻¹ • B)
    rw [map_smul Q, smul_apply, map_smul, sq, mul_smul]
  · exact ContinuousLinearMap.ext fun A ↦ (map_smul v x⁻¹ A).symm
