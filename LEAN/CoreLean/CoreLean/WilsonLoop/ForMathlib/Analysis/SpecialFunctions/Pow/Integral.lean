module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Local integrability of `‖x‖^{-s}`

On a finite-dimensional real normed space `E` with an additive Haar measure, `x ↦ ‖x‖^{-s}` is
locally integrable for `s < dim E`.  This is the case `f x = ‖x‖^{-s}` of Mathlib's
`locallyIntegrable_of_norm_le_rpow`, which needs `dim E ≥ 1`; in dimension `0` the condition
`s < 0` makes the function continuous.

## Main statements

* `MeasureTheory.locallyIntegrable_rpow_neg_norm`: `x ↦ ‖x‖^{-s}` is locally integrable for
  `s < dim E`; `MeasureTheory.locallyIntegrable_rpow_neg_norm_add`: so is `x ↦ ‖x + a‖^{-s}`.
* `MeasureTheory.LocallyIntegrable.comp_add_right`: local integrability is invariant under the
  translations, for a right-invariant measure.
-/

@[expose] public section

open Module

namespace MeasureTheory

/-- **Local integrability is invariant under the translations** `x ↦ x + a`, for a
right-invariant measure. -/
theorem LocallyIntegrable.comp_add_right {G F : Type*} [AddGroup G] [TopologicalSpace G]
    [ContinuousAdd G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G} [μ.IsAddRightInvariant]
    [NormedAddCommGroup F] {f : G → F} (hf : LocallyIntegrable f μ) (a : G) :
    LocallyIntegrable (fun x ↦ f (x + a)) μ := fun x ↦ by
  obtain ⟨s, hs, hfs⟩ := hf (x + a)
  exact ⟨(· + a) ⁻¹' s, (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hs,
    ((measurePreserving_add_right μ a).integrableOn_comp_preimage
      (measurableEmbedding_addRight a)).2 hfs⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **`x ↦ ‖x‖^{-s}` is locally integrable for `s < dim E`**, for an additive Haar measure on a
finite-dimensional real normed space. -/
theorem locallyIntegrable_rpow_neg_norm {s : ℝ} (hs : s < finrank ℝ E) :
    LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (-s)) μ := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h | h
  · rw [h, Nat.cast_zero] at hs
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr (neg_nonneg.2 hs.le)).locallyIntegrable
  exact locallyIntegrable_of_norm_le_rpow h hs (C := 1)
    (.of_forall fun x ↦ by rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)])
    (measurable_norm.pow_const _).aestronglyMeasurable

/-- **`x ↦ ‖x + a‖^{-s}` is locally integrable for `s < dim E`**, for an additive Haar measure on a
finite-dimensional real normed space. -/
theorem locallyIntegrable_rpow_neg_norm_add {s : ℝ} (hs : s < finrank ℝ E) (a : E) :
    LocallyIntegrable (fun x : E ↦ ‖x + a‖ ^ (-s)) μ :=
  (locallyIntegrable_rpow_neg_norm hs).comp_add_right a

end MeasureTheory
