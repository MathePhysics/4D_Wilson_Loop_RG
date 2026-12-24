module

public import CoreLean.RetainedCriticalConverse

@[expose] public section

/-! The real preimage and axial uniqueness at the chosen critical pair. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  PairConcrete RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- Real competitors have a preimage for the same physical linearising map,
and the admissible axial representative of the zero move is the base field. -/
structure RetainedCriticalComparisonAt {hG : G.LieInput} {U : Cfg}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (a₅ : ℝ) : Prop where
  preimage : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → InLandauGauge S hG Ω U A →
    landauFieldNorm U (fun _ => 1) A ≤ a₅ →
    ∃ B : Forms, (∀ i x, B i x ∈ G.lie) ∧ retainedCriticalTransform d B = A ∧
      InLandauGauge S hG Ω U B ∧
      retainedLinearisingAverage Ω U B = retainedLinearisingConstraint Ω U A ∧
      landauFieldNorm U (fun _ => 1) B ≤ 2 * landauFieldNorm U (fun _ => 1) A
  zero_axial : ∀ u : Fine → Matˣ, (∀ x, u x ∈ G.carrier) → RetainedGauge.Admissible S .mean U u →
    InAxialGauge S .mean U (U.gauge u) → U.gauge u = U

end

end CoreLean.WalkLocal