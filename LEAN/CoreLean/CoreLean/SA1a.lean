module

public import CoreLean.UnitFormLocal
public import CoreLean.SA1b

@[expose] public section

/-! # `lem:space-admissible`, SA1a: the scales of the cubes of the walks

* `walkSeq_Ω`: the domains of the walk sequence are those of the old sequence.
* `scale_le_of_InD`: a cube of `𝒟` of the walk sequence of the step `n` has a scale `≤ n`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ}

theorem walkSeq_Ω (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (j : ℕ) : (walkSeq S n mw hmw hC).Ω j = (oldSeq S n).Ω j := rfl

/-- **A cube of `𝒟` of the walk sequence of the step `n` has a scale `≤ n`**: the old sequence has no domain of an
index `> n`, and one of the cubes of the grid at the corner of a cube of `𝒟` lies in the domain of its scale. -/
theorem scale_le_of_InD {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) {q : Cube (walkSeq S n mw hmw hC) hM hR}
    (hq : (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD q) : (q.1 : ℕ) ≤ n := by
  by_contra hlt
  obtain ⟨ε, hb, -, -⟩ := hq
  have hmem := hb (mem_gcube_self _ _ _)
  have hΩ : (walkSeq S n mw hmw hC).Ω (q.1 : ℕ) = ∅ := by
    rw [walkSeq_Ω]; exact oldSeq_Ω_gt S (by omega)
  change qT _ _ ∈ (walkSeq S n mw hmw hC).Ω (q.1 : ℕ) at hmem
  rw [hΩ] at hmem
  exact hmem

end WalkFamilies
end CoreLean

end
