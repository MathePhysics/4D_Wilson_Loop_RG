module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lower integrals and dilations of a normed space

Mathlib (`Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean`) computes the Bochner integral of
`x ↦ f (R • x)` over a set, for an additive Haar measure of a finite-dimensional real normed space.
This file adds the same formula for lower integrals.  A Mathlib candidate, next to
`MeasureTheory.Measure.setIntegral_comp_smul_of_pos`.

## Main statements

* `MeasureTheory.Measure.setLIntegral_comp_smul_of_pos`.
-/

@[expose] public section

open Module Set

open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The lower integral over a set `s` of `x ↦ f (R • x)`, for `R > 0`, in terms of that of `f` over
`R • s`: the companion of `setIntegral_comp_smul_of_pos`, for every function `f`. -/
theorem setLIntegral_comp_smul_of_pos (f : E → ℝ≥0∞) {R : ℝ} (s : Set E) (hR : 0 < R) :
    ∫⁻ x in s, f (R • x) ∂μ =
      ENNReal.ofReal (R ^ finrank ℝ E)⁻¹ * ∫⁻ x in R • s, f x ∂μ := by
  have hm : MeasurableEmbedding fun x : E ↦ R • x :=
    (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding
  have hs : (fun x : E ↦ R • x) ⁻¹' (R • s) = s := by
    rw [← image_smul, preimage_image_eq _ hm.injective]
  conv_lhs => rw [← hs]
  rw [← hm.lintegral_map, ← hm.restrict_map, map_addHaar_smul _ hR.ne', restrict_smul,
    lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.2 (pow_pos hR _))]

end MeasureTheory.Measure
