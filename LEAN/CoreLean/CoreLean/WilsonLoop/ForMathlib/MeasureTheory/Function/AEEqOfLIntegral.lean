module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Comparing measures with densities

For a σ-finite measure, `withDensity_le_withDensity_iff` characterises domination by
almost everywhere comparison. Only the smaller density needs to be a.e. measurable.
This complements `withDensity_eq_iff_of_sigmaFinite`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} [SigmaFinite μ] {f g : α → ℝ≥0∞}

/-- Domination of measures with densities implies a.e. domination of their densities. -/
theorem ae_le_of_withDensity_le (hf : AEMeasurable f μ)
    (h : μ.withDensity f ≤ μ.withDensity g) : f ≤ᵐ[μ] g := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hf fun s hs _ ↦ ?_
  rw [← withDensity_apply _ hs, ← withDensity_apply _ hs]
  exact h s

/-- Two measures with densities are ordered exactly when their densities are ordered a.e.,
provided the first density is a.e. measurable. -/
theorem withDensity_le_withDensity_iff (hf : AEMeasurable f μ) :
    μ.withDensity f ≤ μ.withDensity g ↔ f ≤ᵐ[μ] g :=
  ⟨ae_le_of_withDensity_le hf, withDensity_mono⟩

end MeasureTheory
