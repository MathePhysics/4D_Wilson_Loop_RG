module

public import CoreLean.WilsonLoop.Core.CutoffIntegralBound
public import CoreLean.WilsonLoop.Core.FluctuationCoordinateSymm

/-!
# Change of variables in the fluctuation integral

Core (`BALABAN_CORE.tex`), the proof of `prop:polarisation`(ii), with `eq:step-torus-identity`: a linear bijection of the fluctuations which preserves the Lebesgue
measure, the form, the cut-off, and the exponent, preserves the fluctuation integral (`fluctIntegral_eq_of_equiv`).  The pull-back along a symmetry of the lattice
preserves the measure (`LatticeSymm.measurePreserving_lieFormPullback`) and the cut-off (`fluctCutoff_lieFormPullback`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **Change of variables in the fluctuation integral**: a linear bijection which preserves the Lebesgue measure, the form, the cut-off, and, where the cut-off does
not vanish, the exponent, preserves the integral. -/
theorem fluctIntegral_eq_of_equiv {β β' : Type*} [Fintype β] [Fintype β'] {Q : QuadraticForm ℝ (β → LieSpace hG)} {Q' : QuadraticForm ℝ (β' → LieSpace hG)}
    {χ : ℝ → ℝ} {g : ℝ} {X : (β → LieSpace hG) → ℝ} {X' : (β' → LieSpace hG) → ℝ} (P : (β → LieSpace hG) ≃ₗ[ℝ] (β' → LieSpace hG))
    (hP : MeasurePreserving P volume volume) (hQ : ∀ A, Q' (P A) = Q A) (hχ : ∀ A, fluctCutoff hG χ g (P A) = fluctCutoff hG χ g A)
    (hX : ∀ A, fluctCutoff hG χ g A ≠ 0 → X' (P A) = X A) : fluctIntegral Q' χ g X' = fluctIntegral Q χ g X := by
  have he : MeasurableEmbedding P := P.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h1 : ∀ A, fluctIntegrand χ g X' (P A) = fluctIntegrand χ g X A := fun A => by
    rw [fluctIntegrand, fluctIntegrand, hχ]
    by_cases h0 : fluctCutoff hG χ g A = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hX A h0]
  have h2 : ∫ A, Real.exp (-Q' A / 2) = ∫ A, Real.exp (-Q A / 2) := by
    rw [← hP.integral_comp he]
    simp only [hQ]
  rw [fluctIntegral, fluctIntegral, gaussianOfForm_def, gaussianOfForm_def, integral_tilted, integral_tilted, h2, ← hP.integral_comp he]
  simp only [hQ, h1]

/-- The cut-off is invariant under the pull-back of the fluctuations. -/
theorem fluctCutoff_lieFormPullback {n : ℕ} (k : LatticeSymm n) {V : Config N n} (hV : LatticeKappa.IsGField G V) {T T' : Finset (Fin 4 × Site n)}
    (hT : ∀ b, k.imageBond b ∈ T ↔ b ∈ T') (χ : ℝ → ℝ) (g : ℝ) (A : T → LieSpace hG) :
    fluctCutoff hG χ g (k.lieFormPullback hG hV T T' hT A) = fluctCutoff hG χ g A :=
  Fintype.prod_equiv (k.bondPermOn T T' hT) _ _ fun b => by
    rw [LatticeSymm.lieFormPullback_apply, LatticeSymm.val_pullbackWeight_eq_formWeight, LatticeSymm.norm_formWeight k hV]

end CoreLean.WilsonLoop

end
