module

public import CoreLean.LAChartTransport
public import CoreLean.GridDG23

@[expose] public section

/-! # The scales of the minimal sequences of corresponding sets under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the gauge of a cube is formed [...] from the
minimal sequence of `□₀`". The settings of the charts of the cubes are the reblockings `A` of the minimal sequences of
`□₀` (`cubeT`, equal to those over the walk torus by `minimalSeq_walkSeq`). A grid map `τ` of the walk tori is a grid map
of these settings as well, its data reading the sequences only through the sites. When the minimal domains of `Z` and
`Z'` correspond (`τ(𝐞⁻¹Ω_i(Z)) = 𝐞'⁻¹Ω_i(Z')` for `1 ⩽ i ⩽ m`, the hypothesis `hΩ` of `lem:derived-grid-maps`, with
`𝐞⁻¹Ω_i(Z) ⊆ X`), a site of `X` lies in a domain iff its image lies in the corresponding one (`minSeq_Ω_iff`), so the scales, the greatest indices of the domains containing a site, agree
(`minimal_sc_map`).
* `minimal_sc_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] (P : DerivedConstants hG G.T.L) {mc m : ℕ}
  (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
  (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : P.m₁ ≤ mc)

local notation "A" => retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
  (retained_base_cells hm₁)

/-- **The scales of a site of `X` and of its image in corresponding minimal sequences agree.** -/
theorem minimal_sc_map
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    (A').toDomSeq.sc (G.τ.map x) = (A).toDomSeq.sc x := by
  -- a site of `X` lies in a domain of `A` iff its image lies in the corresponding domain of `A'`
  have hcorr : ∀ j, G.τ.map x ∈ (A').toDomSeq.Ω j ↔ x ∈ (A).toDomSeq.Ω j := fun j => by
    exact (SeqDom.mem_toDomSeq_Ω (A')).trans
      ((G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hx j).symm.trans (SeqDom.mem_toDomSeq_Ω (A)).symm)
  have hk' : (A').toDomSeq.k = (A).toDomSeq.k := G.hk
  have h1 := (A').toDomSeq.mem_sc (G.τ.map x)
  have h2 := (A).toDomSeq.mem_sc x
  refine le_antisymm ?_ ?_
  · show (A').toDomSeq.sc (G.τ.map x) ≤ Nat.findGreatest (fun j => x ∈ (A).toDomSeq.Ω j) (A).toDomSeq.k
    exact Nat.le_findGreatest (((A').toDomSeq.sc_le _).trans_eq hk') ((hcorr _).1 h1)
  · show (A).toDomSeq.sc x ≤ Nat.findGreatest (fun j => G.τ.map x ∈ (A').toDomSeq.Ω j) (A').toDomSeq.k
    exact Nat.le_findGreatest (((A).toDomSeq.sc_le _).trans_eq hk'.symm) ((hcorr _).2 h2)

end WGrid
end GridMaps
end CoreLean

end
