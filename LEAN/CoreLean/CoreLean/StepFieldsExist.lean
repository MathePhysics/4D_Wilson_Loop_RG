module

public import CoreLean.LAStepChart
public import CoreLean.RAF34

@[expose] public section

/-! # The field of the fluctuation represents the minimal configuration

`prop:localised-action` and the potentials of Section 12 are read at one setting of the step, with the constants of `thm:minimiser`. The potentials of the
rest of the exponent (`eq:inner-exponent`) are functions of the field `𝓗(𝔟(A)) - 𝓗(0)` of a critical solution of the old sequence, and the exponent is a
function of the minimal configuration `U_n(A)`. That the second is a gauge transform of the configuration moved by the first is part of the proof of
`prop:localised-action`(i) (`ChartFacts.min_inputs`); here it is stated as a property of the constants, as `StepDataExist` is.
* `StepFieldsExist`. -/

open scoped Matrix.Norms.L2Operator

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal
  CompressedInverse SequenceOperators ConcretePairing SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The minimal configurations of the old sequence are represented by a critical solution**, for the constants `a^v₀`, `a^v₁`, `B₃`, `ε_*` of the
step data: with numbers `m₁`, `R₂`, `N_w`, `a₈`, `a₄` which depend on these constants only, at every setting of a step there is a chart `d` of
`thm:critical` at the background such that, for every field `A` with values in `𝔤` with `‖B'(gA)‖ ≤ b ≤ a₈`, the form `𝓗(𝔟(A)) - 𝓗(0)` has its values
in `𝔤`, and every minimal configuration `U_n` on the support for the data moved by `B'(gA)` is a gauge transform of `e^{ia₀(𝓗(𝔟(A)) - 𝓗(0))}U` there,
by the principal admissible transformation if `U_n` is in the axial gauge relative to `U`, and
is regular and critical. -/
def StepFieldsExist (hG : G.LieInput) (R₀ : SeqDom) (rM aV0 aV1 B₃ εBF : ℝ) : Prop :=
  ∃ (m₁ R₂ Nw : ℕ) (a₈ a₄ : ℝ), 0 < a₈ ∧ 0 < a₄ ∧
    ∀ (S : SeqDom) (n : ℕ) (hm : m₁ ≤ S.mM), S.L = R₀.L → n < S.k → R₂ ≤ (reblockOf S m₁ hm).R →
      10 * S.L ^ S.mM < S.L ^ S.mT → S.Ω (n + 2) = ∅ →
    ∀ (Ω : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S))), S.IsWide Ω →
      (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (((S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k 0) ∧
        Ω = ⋃ x ∈ C, cell (((S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k 0) x) →
    ∀ {mw RW : ℕ}, WalkFamilies.IsWalkSupport S n mw RW Ω W → Nw ≤ S.L ^ mw →
    ∀ (D : StepData hG S aV0 aV1 B₃ εBF W) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = averaged S D.U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∃ (α B_H C₆ : ℝ) (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG D.U α a₄ B_H C₆ Ω),
      ∀ (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, A μ x ∈ G.lie) →
        (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM → ∀ b ≤ a₈, ‖Bprime σ ((g : ℂ) • A)‖ ≤ b →
        (∀ μ x, (retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d
              (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
            retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d 0) μ x ∈ G.lie) ∧
        ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
          SupportedMinimalField (oldSeq (reblockOf S m₁ hm) n) hG W aV0 (movedData (reblockOf S m₁ hm) n D.U (Bprime σ ((g : ℂ) • A)))
            (restrictSupport (oldSeq (reblockOf S m₁ hm) n) W Un) →
          (∃ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) ∧
            (InAxialGauge (oldSeq S n) .mean D.U Un → u = principalAdmissibleTransformation (oldSeq S n) .mean D.U
              (expMul (aC S) (retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d
                  (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG
                    (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
                retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d 0) D.U)) ∧
            restrictSupport (oldSeq S n) W Un = restrictSupport (oldSeq S n) W
              ((expMul (aC S) (retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d
                  (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
                retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d 0) D.U).gauge u)) ∧
          SupportedRegularField (oldSeq S n) hG W (restrictSupport (oldSeq S n) W Un)
            (B₃ * (2 * ((S.L : ℝ) ^ (2 : ℕ) * (B₃ * D.ε₁)) + 8 * b)) ∧
          SupportedCriticalField (oldSeq S n) hG W (restrictSupport (oldSeq S n) W Un)

end RetainedUnit
end CoreLean
