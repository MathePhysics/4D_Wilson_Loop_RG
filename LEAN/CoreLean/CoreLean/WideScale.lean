module

public import CoreLean.WalkIsWide

@[expose] public section

/-! # The scale at the boundary of a wide domain

A wide Dirichlet domain contains the points within `5a₁` of `Ω_1`. So a site next to a point outside the domain is not in
`Ω_1`, and its scale is `0` (`scale_zero_of_not_mem`): next to the boundary the blocks are single sites. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds

variable {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **A site next to the complement of a wide domain has the scale `0`.** -/
lemma scale_zero_of_not_mem (hW : WideDom S (S.ef ⁻¹' ΩD)) {x n : Site (SequenceAverages.N0 S)} (hn : S.ef n ∉ ΩD)
    (hd : Blocks.dinf n x ≤ 1) : S.toDomSeq.sc x = 0 := by
  by_contra h
  refine hn (hW n x ((S.toDomSeq.mem_iff x 1).2 (Nat.one_le_iff_ne_zero.2 h)) (hd.trans ?_))
  have := S.three_le_L
  omega

end CoreLean.WalkFamilies
