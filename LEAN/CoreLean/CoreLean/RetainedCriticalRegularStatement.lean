module

public import CoreLean.RetainedVariationalProblem

@[expose] public section

/-! The improvement of the regularity of a critical configuration. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- One application of the local improvement, at fixed physical data. -/
def RetainedCriticalRegularStep {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (cLC BLC ε₁ : ℝ) : Prop :=
  ∀ ε₀ : ℝ, 0 ≤ ε₀ → ε₀ ≤ cLC → RegularField S hG U ε₀ →
    RegularField S hG U (max (BLC * ε₁) (ε₀ / 2))

/-- The uniform statement of `lem:critical-regular` on the torus. -/
def RetainedCriticalRegularTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) : Prop :=
  ∃ (R₃ : ℕ) (cLC BLC : ℝ), R₁ ≤ R₃ ∧ 0 < cLC ∧ 1 ≤ BLC ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ → R₃ ≤ S.R →
    ∀ (U : Config N (SequenceAverages.N0 S)) (V : LBond S → Matˣ) (ε₀ ε₁ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ cLC → 0 ≤ ε₁ → BLC * ε₁ ≤ cLC →
      RegularData S V ε₁ → U ∈ DataFibre S G V → CriticalField S hG U →
      RegularField S hG U ε₀ →
      RegularField S hG U (max (BLC * ε₁) (ε₀ / 2)) ∧
        ∀ ε : ℝ, 0 < ε → BLC * ε₁ ≤ ε → RegularField S hG U ε

end

end CoreLean.RetainedVariational
