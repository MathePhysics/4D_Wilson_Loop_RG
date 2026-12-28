module

public import CoreLean.UnitFormLocal

@[expose] public section

/-!
# The wide condition for the walk sequence, for domains given over the sequence of the step

The walk sequence of a step has the same fine lattice as the sequence `S`. `fact_isWide_walkSeq` applies to a domain whose
type is written with the walk sequence; `fact_isWide_walkSeqS` is the same fact for a domain whose type is written with `S`,
as in the structures of a step.
-/

open Set

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge RetainedUnit RetainedGauge RetainedVariational

/-- **A domain which is wide for `S` is wide for the walk sequence**, for a domain whose type is written with `S`. -/
instance fact_isWide_walkSeqS (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (ΩD : Set (Tor (ellT S.L S.mT))) [h : Fact (S.IsWide ΩD)] :
    Fact ((walkSeq S n mw hmw hC).IsWide ΩD) := ⟨isWide_oldSeq n h.out⟩

end WalkFamilies
end CoreLean

end
