import CoreLean.LAOpsTransport
import CoreLean.GridC2b
import CoreLean.GridQData

/-! # The remainder of the constraint and the quadratic average under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the remainder `𝖢` and the quadratic average
`𝖢^{(2)}` of the triple are read at the rows of `Z`. At a row `c` of `Z` near a cube `□` with `CubeOK` (`NearB`: the
scale of `c` at most that of `□` plus one, the first end within `5L^{m_w + j(□)}` of its centre), the map
`A ↦ B^{(j)}(c)` of the second sequence at the image row `τc` is that of the first on forms which agree on the fine box
of the radius `radL` about the first end (`remMap_near`), the averages `Q` agree (`Q_near`), and so do the second
derivatives `𝖢^{(2)}` (`C2_near`); the transports of the forms agree on these boxes (`tF_box`). So the remainder and the
quadratic rows at the transported supported forms are the transported rows (`remainder_transport`,
`quadratic_transport`).
* `remainder_transport`, `quadratic_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}
  {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}

/-- The transport on `𝐞⁻¹Z` of a supported form is its transport on `X`. -/
lemma spaceMap_val_X (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (A : retainedTripleFineSpace (S := G.T) hG Z) :
    (spaceMap hG hZX hZZ A).val = G.τ.transportF1 G.X A.val := by
  rw [spaceMap_val, transportF1_supp hZX _ (space_vanish hG A)]

/-- **The remainder of the constraint is carried** at the rows of `Z`, each near a cube with `CubeOK`. -/
theorem remainder_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')}
    (hrow : ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK V V' q ∧ G.NearB q c.val)
    (Y : retainedTripleFineSpace (S := G.T) hG Z) :
    retainedTripleSetRemainder (S := G.T') Z' V' (spaceMap hG hZX hZZ Y).val =
      zRowMap (Z' := Z') (retainedTripleSetRemainder (S := G.T) Z V Y.val) := by
  funext c'
  obtain ⟨c, hcc⟩ := rows_surj hZX hZZ c'
  rw [zRowMap_apply hZX _ c c' hcc]
  obtain ⟨q, hq, hB⟩ := hrow c
  have hc := initialFine_row_mem hZX c
  rw [spaceMap_val_X]
  unfold retainedTripleSetRemainder
  rw [← hcc]
  unfold RemainderLink.Cseq
  rw [RemainderLink.Lseq_apply, RemainderLink.Lseq_apply, G.ac_lbMap,
    G.remMap_near hq c.val hc hB Y.val _ (G.tF_box hq c.val hc hB Y.val),
    G.Q_near hq Y.val c.val hc hB.1 hB.2]

/-- **The quadratic rows are carried** at the rows of `Z`, each near a cube with `CubeOK`. -/
theorem quadratic_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')}
    (hrow : ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK V V' q ∧ G.NearB q c.val)
    (A B : retainedTripleFineSpace (S := G.T) hG Z) :
    retainedTripleSetQuadratic (S := G.T') Z' V' (spaceMap hG hZX hZZ A).val (spaceMap hG hZX hZZ B).val =
      zRowMap (Z' := Z') (retainedTripleSetQuadratic (S := G.T) Z V A.val B.val) := by
  funext c'
  obtain ⟨c, hcc⟩ := rows_surj hZX hZZ c'
  rw [zRowMap_apply hZX _ c c' hcc]
  obtain ⟨q, hq, hB⟩ := hrow c
  have hc := initialFine_row_mem hZX c
  rw [spaceMap_val_X, spaceMap_val_X]
  unfold retainedTripleSetQuadratic
  rw [← hcc]
  exact G.C2_near hq c.val hc hB A.val B.val _ _ (G.tF_box hq c.val hc hB A.val) (G.tF_box hq c.val hc hB B.val)

end WGrid
end GridMaps
end CoreLean
