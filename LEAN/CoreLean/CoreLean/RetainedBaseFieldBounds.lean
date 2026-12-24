module

public import CoreLean.SeqDomFine
public import CoreLean.BlockHolonomiesII
public import CoreLean.SupportContinuation

@[expose] public section

/-! Local plaquette and current bounds for the real gauge field. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages LatticePaths BlockHolonomies
open scoped Matrix.Norms.L2Operator

/-- The bounds on the neighbourhood, using the largest layer common to
the plaquette corners or the bond endpoints. -/
def RetainedBaseFieldBounds {N : ℕ} {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (Z : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (α : ℝ) : Prop :=
  ∀ j ≤ S.k,
    PlaqBoundHS U (Z ∩ S.toDomSeq.Ω j) (α * (a0 S / sp S.L S.k j)^2) ∧
    ∀ μ x, x ∈ Z ∩ S.toDomSeq.Ω j → x + unit _ μ ∈ Z ∩ S.toDomSeq.Ω j →
      SupportCont.Six (PlaqIn Z) μ x →
      ‖current (a0 S : ℂ) hG U μ x‖ ≤ α / (sp S.L S.k j)^3

end CoreLean.WalkLocal
