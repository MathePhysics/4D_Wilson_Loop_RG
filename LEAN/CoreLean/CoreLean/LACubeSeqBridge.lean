import CoreLean.LAChartUnique

/-! # The minimal sequences of a set over a sequence and over its walk sequence

BALABAN_CORE.tex, `def:minimal-sequence`: the domains `Ω_0 = 𝕋 ⊃ Ω_1(X) ⊃ Ω_2(X) ⊃ …` of the minimal sequence of a set
`X` are formed from the cubes of the grids `π^{M_c}_j` of the torus alone. They read the sequence only through `L`,
`k`, and `m_𝕋`, which the walk sequence `walkSeq S n m_w` (a reblocking of `oldSeq S n`) shares with `S`. So the
minimal sequences of `X` over `S` and over its walk sequence are the same (`minimalSeq_walkSeq`), and with them the
settings of the charts of the cubes `□₀` and of the boxes (`cubeT`, `zoneT`, reblockings of these minimal sequences)
are those of `lem:derived-grid-maps` on the walk torus.
* `minimalDomain_walkSeq`, `minimalSeq_walkSeq`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices WalkLocal WalkFamilies RetainedUnit

/-- **The minimal domains over a sequence and over its walk sequence agree**, by induction over the index. -/
theorem minimalDomain_walkSeq (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (m₁ mc : ℕ) (X : Set (Tor (ellT S.L S.mT))) (i : ℕ) :
    minimalDomain (walkSeq S n mw hmw hC) m₁ mc X i = minimalDomain S m₁ mc X i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | j + 2, ih =>
      show minimalNext (walkSeq S n mw hmw hC) mc (j + 1) (minimalDomain (walkSeq S n mw hmw hC) m₁ mc X (j + 1)) =
        minimalNext S mc (j + 1) (minimalDomain S m₁ mc X (j + 1))
      rw [ih (j + 1) (by omega)]
      rfl

/-- **The minimal sequences over a sequence and over its walk sequence are the same.** -/
theorem minimalSeq_walkSeq (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (m₁ mc j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (hj : j ≤ S.k)
    (hmc : mc ≤ S.mT) :
    minimalSeq (walkSeq S n mw hmw hC) m₁ mc X j hj hmc = minimalSeq S m₁ mc X j hj hmc := by
  unfold minimalSeq
  congr 1
  funext i
  rw [minimalDomain_walkSeq]
  rfl

end RetainedSmallField
end CoreLean

end
