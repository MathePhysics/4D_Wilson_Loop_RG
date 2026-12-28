module

public import CoreLean.RetainedBackgroundTripleMatch

@[expose] public section

/-! Uniqueness in the two physical linearising charts. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge WalkLocal PairConcrete SFBounds BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Ln[" ν "]" => retainedLinearisingLayerNorm Ω (fun _ => 1) ν
local notation "Vn[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The two linearising maps agree on the intersection of the chart
balls, by uniqueness in the larger of their two constraint radii. -/
theorem retained_background_linearising_agrees (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (D₂ : Forms → Rows) (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) (r₂ : ℝ)
    (h₁ : Vn[A] ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
    (h₂ : Ln[D₂ A] ≤ r₂)
    (heq : D₂ A = retainedConstraintRemainder Ω U
      (A - retainedLinearisingHpi hG Ω U (current (aC S) hG U) (D₂ A)))
    (hUnique : ∀ ν : Rows, (∀ c, ν c ∈ G.lieC) → Ln[ν] ≤ r₂ →
      ν = retainedConstraintRemainder Ω U
        (A - retainedLinearisingHpi hG Ω U (current (aC S) hG U) ν) → ν = D₂ A) :
    D₂ A = d.D A := by
  let r₁ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
  have hSol := d.linearising.solves A h₁
  rcases le_total r₂ r₁ with h | h
  · have hUniq := d.linearising.fixed A h₁
    exact hUniq.unique ⟨h₂.trans h, heq⟩ hSol
  · have hBase := d.base_linearising.1
    dsimp only at hBase
    have hZero : AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms)) = U := by
      have hTrunc : truncD S (S.ef ⁻¹' Ω) (0 : Forms) = 0 := by
        funext i x
        unfold truncD
        split <;> rfl
      rw [hTrunc, RelativeAverage.moveC_zero]
    rw [hZero] at hBase
    have hLie := (hBase A hA h₁).2.2.2.1
    exact (hUnique (d.D A) hLie (hSol.1.trans h) hSol.2).symm

end

end CoreLean.RetainedVariational
