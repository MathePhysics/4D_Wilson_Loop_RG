module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section

/-!
# Local integrability of `‖x‖^{-s}`

On a finite-dimensional real normed space `E` with an additive Haar measure, `x ↦ ‖x‖^{-s}` is
locally integrable for `s < dim E`.  This is the case `f x = ‖x‖^{-s}` of Mathlib's
`locallyIntegrable_of_norm_le_rpow`, which needs `dim E ≥ 1`; in dimension `0` the condition
`s < 0` makes the function continuous.

## Main statements

* `MeasureTheory.locallyIntegrable_rpow_neg_norm`: `x ↦ ‖x‖^{-s}` is locally integrable for
  `s < dim E`.
-/

open Module

namespace MeasureTheory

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

end MeasureTheory
