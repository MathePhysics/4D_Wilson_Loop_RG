module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityOfReal

/-!
# Integration along a map with a density on the target

## Main results

Given the density of the image measure, `MeasureTheory.integrable_comp_iff_of_map_eq_withDensity`
and `MeasureTheory.integral_comp_of_map_eq_withDensity` transfer integrability and Bochner
integrals from a source measure to a reference measure on the target.

## Implementation notes

The change of measure uses the real-density versions of the formulas in
`Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean`. The observable needs
almost everywhere strong measurability only for the image measure.
-/

public section

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure α} {μ : Measure β} {φ : α → β} {w : β → ℝ}

/-- When the image of `ν` under `φ` has density `w` with respect to `μ`, the pullback of
`g` is integrable for `ν` exactly when `w • g` is integrable for `μ`. -/
theorem integrable_comp_iff_of_map_eq_withDensity
    (hφ : AEMeasurable φ ν) (hw : 0 ≤ᵐ[μ] w) (hm : AEMeasurable w μ)
    (he : ν.map φ = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    {g : β → E} (hg : AEStronglyMeasurable g (ν.map φ)) :
    Integrable (g ∘ φ) ν ↔ Integrable (fun x ↦ w x • g x) μ := by
  rw [← integrable_map_measure hg hφ, he, integrable_withDensity_ofReal_iff hw hm]

/-- When the image of `ν` under `φ` has density `w` with respect to `μ`, the integral of
the pullback of `g` equals that of `w • g`, even in the nonintegrable case. -/
theorem integral_comp_of_map_eq_withDensity
    (hφ : AEMeasurable φ ν) (hw : 0 ≤ᵐ[μ] w) (hm : AEMeasurable w μ)
    (he : ν.map φ = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    {g : β → E} (hg : AEStronglyMeasurable g (ν.map φ)) :
    (∫ y, g (φ y) ∂ν) = ∫ x, w x • g x ∂μ := by
  rw [← integral_map hφ hg, he, integral_withDensity_ofReal_eq_integral_smul hw hm]

/-- The integrability criterion and integral identity for the same observable. -/
theorem Measure.integrable_comp_iff_and_integral_comp_of_map_eq_withDensity
    (hφ : AEMeasurable φ ν) (hw : 0 ≤ᵐ[μ] w) (hm : AEMeasurable w μ)
    (he : ν.map φ = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (g : β → E) (hg : AEStronglyMeasurable g (ν.map φ)) :
    (Integrable (g ∘ φ) ν ↔ Integrable (fun x ↦ w x • g x) μ) ∧
      (∫ y, g (φ y) ∂ν) = ∫ x, w x • g x ∂μ :=
  ⟨integrable_comp_iff_of_map_eq_withDensity hφ hw hm he hg,
    integral_comp_of_map_eq_withDensity hφ hw hm he hg⟩

end MeasureTheory
