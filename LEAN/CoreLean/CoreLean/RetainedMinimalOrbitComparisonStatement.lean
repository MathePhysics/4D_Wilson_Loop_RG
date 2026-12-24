module

public import CoreLean.RetainedMinimalOrbitStatement
public import CoreLean.RetainedNearbyCriticalStatement
public import CoreLean.RetainedCriticalComparisonStatement
public import CoreLean.RetainedAxialRepresentative

@[expose] public section

/-! Global comparison and uniqueness on the physical regular data fibre. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  RetainedAxialRepresentative PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- The zero-move uniqueness argument uses the critical field at its
improved regularity. The improvement is a named input from the critical
regularity lemma. -/
def RetainedMinimalOrbitUniquenessAt (hG : G.LieInput) (U : Cfg) (V : LBond S → Matˣ)
    (aV0 αlc : ℝ) : Prop :=
  (∀ W : Cfg, W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
    RegularField S hG W αlc) →
  ∀ W : Cfg, (W ∈ DataFibre S G V ∧ RegularField S hG W aV0 ∧ CriticalField S hG W) ↔
    ∃ u : Fine → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u

/-- The solution on the conjugated data of the final truncation, brought
back to the original data by its extension gauge. -/
def retainedMinimalOrbitCandidate {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (V : LBond S → Matˣ)
    (v : Fine → Matˣ) : Cfg :=
  let V' := gaugeLayerData S V v
  let b := constraintField S .mean V' (layerData S U)
  let A := retainedCriticalSolution d (fun c => b c.val)
  (constraintChartMove S U A).gauge (fun x => (v x)⁻¹)

/-- Comparison with every regular competitor in the original data fibre,
using the actual solution selected in the final truncation. -/
def RetainedMinimalOrbitComparisonAt {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (V : LBond S → Matˣ)
    (v : Fine → Matˣ) (aV0 : ℝ) : Prop :=
  let U' := retainedMinimalOrbitCandidate d V v
  RegularField S hG U' aV0 → MinimalField S hG aV0 V U'

end

end CoreLean.RetainedVariational