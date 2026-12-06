import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# The Haar scalar factor of a linear equivalence: `|det|` and block-triangular maps

For a continuous linear automorphism `e` of a finite-dimensional real vector space and any
additive Haar measure `μ`, the Haar scalar factor of `e` relative to `μ` and `μ`
(`ContinuousAddEquiv.addHaarScalarFactor`) is `|det e|`; so is Mathlib's
`addEquivAddHaarChar e`.  The factor of a block lower-triangular equivalence
`(x, y) ↦ (e₁ x, e₂ y + f x)` between two products (`ContinuousLinearEquiv.skewProd`) is the
product of the factors of its diagonal blocks.

## Main statements

* `ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det`.
* `ContinuousLinearEquiv.coe_addEquivAddHaarChar_eq_abs_det`.
* `ContinuousLinearEquiv.addHaarScalarFactor_skewProd`: the factor of a block lower-triangular
  equivalence is the product of the factors of the diagonal blocks.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean`.  Together with the
multiplicativity of the Haar scalar factor (`ContinuousMulEquiv.haarScalarFactor_trans`,
`ContinuousMulEquiv.haarScalarFactor_prodCongr`) and `addHaarScalarFactor_skewProd` it computes the
factor of a block-triangular linear equivalence between two different spaces, as in the change of
variables of [WL] `lem:zero-coupling-family`.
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

/-- **The Haar scalar factor of a block lower-triangular equivalence**
`(x, y) ↦ (e₁ x, e₂ y + f x)` is the product of the factors of its diagonal blocks `e₁`, `e₂`: the
off-diagonal block is a shear, which preserves the product of Haar measures. -/
theorem addHaarScalarFactor_skewProd {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [MeasurableSpace F'] [BorelSpace F'] [FiniteDimensional ℝ F']
    (e₁ : E ≃L[ℝ] E') (e₂ : F ≃L[ℝ] F') (f : E →L[ℝ] F') (μ : Measure E) (μ' : Measure E')
    (ν : Measure F) (ν' : Measure F') [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] [ν'.IsAddHaarMeasure] :
    (e₁.skewProd e₂ f).toContinuousAddEquiv.addHaarScalarFactor (μ.prod ν) (μ'.prod ν') =
      e₁.toContinuousAddEquiv.addHaarScalarFactor μ μ' *
        e₂.toContinuousAddEquiv.addHaarScalarFactor ν ν' := by
  set S := ((ContinuousLinearEquiv.refl ℝ E').skewProd (ContinuousLinearEquiv.refl ℝ F')
    (f ∘L (e₁.symm : E' →L[ℝ] E))).toContinuousAddEquiv
  have hS : MeasurePreserving S (μ'.prod ν') (μ'.prod ν') :=
    (MeasurePreserving.id μ').skew_product (g := fun a b ↦ b + f (e₁.symm a))
      (by fun_prop) (ae_of_all _ fun a ↦ map_add_right_eq_self ν' _)
  have h : (e₁.skewProd e₂ f).toContinuousAddEquiv =
      (e₁.toContinuousAddEquiv.prodCongr e₂.toContinuousAddEquiv).trans S := by
    ext p <;> simp [S]
  rw [h, ContinuousAddEquiv.addHaarScalarFactor_trans (μ'.prod ν') (μ'.prod ν'),
    hS.addHaarScalarFactor_eq_one, mul_one, ContinuousAddEquiv.addHaarScalarFactor_prodCongr]

end ContinuousLinearEquiv
