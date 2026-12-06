import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# The Haar scalar factor of a linear automorphism is `|det|`

For a continuous linear automorphism `e` of a finite-dimensional real vector space and any
additive Haar measure `μ`, the Haar scalar factor of `e` relative to `μ` and `μ`
(`ContinuousAddEquiv.addHaarScalarFactor`) is `|det e|`; so is Mathlib's
`addEquivAddHaarChar e`.

## Main statements

* `ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det`.
* `ContinuousLinearEquiv.coe_addEquivAddHaarChar_eq_abs_det`.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean`.  Together with the
multiplicativity of the Haar scalar factor (`ContinuousMulEquiv.haarScalarFactor_trans`,
`ContinuousMulEquiv.haarScalarFactor_prodCongr`) it computes the factor of a block-triangular
linear equivalence between two different spaces.
-/

open MeasureTheory Measure

namespace ContinuousLinearEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]

/-- **The Haar scalar factor of a linear automorphism is `|det e|`**, for every additive Haar
measure `μ`. -/
theorem coe_addHaarScalarFactor_self_eq_abs_det (e : V ≃L[ℝ] V) (μ : Measure V)
    [μ.IsAddHaarMeasure] :
    (e.toContinuousAddEquiv.addHaarScalarFactor μ μ : ℝ) = |LinearMap.det (e : V →ₗ[ℝ] V)| := by
  have h : μ.map e.toContinuousAddEquiv.symm = ‖LinearMap.det (e : V →ₗ[ℝ] V)‖₊ • μ := by
    ext s hs
    rw [Measure.map_apply (map_continuous _).measurable hs,
      show (e.toContinuousAddEquiv.symm : V → V) = e.symm from rfl,
      addHaar_preimage_continuousLinearEquiv, symm_symm, _root_.smul_apply, nnreal_smul_coe_apply,
      ← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
  rw [ContinuousAddEquiv.addHaarScalarFactor_eq_of_map_symm _ _ _ h, coe_nnNorm,
    Real.norm_eq_abs]

/-- **Mathlib's `addEquivAddHaarChar` of a linear automorphism is `|det e|`.** -/
theorem coe_addEquivAddHaarChar_eq_abs_det (e : V ≃L[ℝ] V) :
    (addEquivAddHaarChar e.toContinuousAddEquiv : ℝ) = |LinearMap.det (e : V →ₗ[ℝ] V)| := by
  rw [← ContinuousAddEquiv.addHaarScalarFactor_self_eq_addEquivAddHaarChar _ addHaar,
    coe_addHaarScalarFactor_self_eq_abs_det]

end ContinuousLinearEquiv
