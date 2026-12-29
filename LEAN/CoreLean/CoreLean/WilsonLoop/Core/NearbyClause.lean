module

public import CoreLean.RAF29

/-!
# The clause on nearby critical configurations
-/

@[expose] public section


namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ΩT[" S "," n "]" => (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))

/-- The clause of `lem:nearby-critical` for all data, at the chart `d`. -/
def NearbyClause {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (S : SeqDom) {U : Config N (SequenceAverages.N0 S)}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (α Cpf a₅ B₅ c₄ cb CJ : ℝ) : Prop :=
  ∀ V : LBond S → Matˣ, (∀ c, V c ∈ G.carrier) →
    RetainedNearbyConstraintDefined S V (layerData S U) →
    nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ a₅ →
    (S.L : ℝ) * B₅ * (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) < c₄ →
    (1 + 10 * B₅) * (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) ≤ cb →
    512 * (B₅ + Real.sqrt N * Cpf) *
      (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) ≤ 1 →
    principalConstraintField S V (layerData S U) = constraintField S .mean V (layerData S U) ∧
    (∀ c, principalConstraintField S V (layerData S U) c ∈ G.lie) ∧
    RetainedNearbyCriticalConclusion hG S U V
      (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) B₅ CJ
      (fun b => retainedCriticalSolution d (fun c => b c.val))
      (fun b => retainedCriticalSolutionOne d (fun c => b c.val))

end

end RetainedUnit
end CoreLean
