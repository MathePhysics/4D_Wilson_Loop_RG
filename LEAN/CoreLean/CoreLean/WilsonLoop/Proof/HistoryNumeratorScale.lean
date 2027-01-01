module

public import CoreLean.WilsonLoop.Proof.ComponentHistory

/-!
# Integrated numerator bounds under changes of normalisation and step

The two runs of [WL] `sec:cauchy-proof` are normalised separately. The integrated
bound from `eq:term-bound` is invariant under positive rescaling of the measure
(`numeratorBoundWith_smulMeasure_iff`) and transport to an equal stopping step
(`ComponentHistory.numeratorBoundWith_castStep_iff`). The latter keeps the history
volumes of `eq:history-quantities`.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace CoreLean.WilsonLoop.StoppingTerms

variable {W : ℂ} {L k : ℕ}

/-- Rescaling the measure in [WL] `sec:cauchy-proof` multiplies both sides of the integrated
bound by the same positive factor, even for terms of zero mass. -/
@[simp]
theorem numeratorBoundWith_smulMeasure_iff (T : StoppingTerms W L k) (c : ℝ≥0) (hc : c ≠ 0)
    {P : ∀ i, T.Component i → ℕ} {B Cw : ℝ} :
    (T.smulMeasure c hc).NumeratorBoundWith P B Cw ↔ T.NumeratorBoundWith P B Cw := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hscale (ℓ : T.expansion.Index) (a : ℝ) :
      ‖(T.smulMeasure c hc).termNumerator ℓ‖ ≤ (T.smulMeasure c hc).mass ℓ * a ↔
        ‖T.termNumerator ℓ‖ ≤ T.mass ℓ * a := by
    rw [termNumerator_smulMeasure, mass_smulMeasure, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc'.le, mul_assoc, mul_le_mul_iff_right₀ hc']
  exact ⟨fun h ↦ ⟨fun ℓ ↦ (hscale ℓ _).1 (h.norm_termNumerator_le ℓ), h.weightConstant_nonneg⟩,
    fun h ↦ ⟨fun ℓ ↦ (hscale ℓ _).2 (h.norm_termNumerator_le ℓ), h.weightConstant_nonneg⟩⟩

/-- Transport of the integrated bound from [WL] `eq:term-bound` with the same history volumes
when the stopping step of the second run is written as the successor of the first. -/
@[simp]
theorem ComponentHistory.numeratorBoundWith_castStep_iff {T : StoppingTerms W L k}
    (H : T.ComponentHistory) {k' : ℕ} (h : k = k') {B Cw : ℝ} :
    (T.castStep h).NumeratorBoundWith (H.castStep h).volume B Cw ↔
      T.NumeratorBoundWith H.volume B Cw := by
  subst h
  rfl

end CoreLean.WilsonLoop.StoppingTerms
