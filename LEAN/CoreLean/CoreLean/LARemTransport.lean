module

public import CoreLean.SRFam
public import CoreLean.GridC2b
public import CoreLean.LAOpsTransport

@[expose] public section

/-! # The remainder of the constraint and the quadratic average under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the remainder `𝖢` and the quadratic average
`𝖢^{(2)}` of the triple are read at the rows of `Z`. At a row `c` of `Z` near a cube `□` with `CubeOK` (`NearB`: the
scale of `c` at most that of `□` plus one, the first end within `5L^{m_w + j(□)}` of its centre), the map
`A ↦ B^{(j)}(c)` of the second sequence at the image row `τc` is that of the first on forms which agree on the fine box
of the radius `radL` about the first end (`remMap_near`), the averages `Q` agree (`Q_near`), and so do the second
derivatives `𝖢^{(2)}` (`C2_near`); the transports of the forms agree on these boxes (`tF_box`). So the remainder and the
quadratic rows at the transported supported forms are the transported rows (`remainder_transport`,
`quadratic_transport`).
The condition `RemBox` of the remainder for a permutation of the directions holds for the forms near `0`
(`eventually_remBox`, the levels of `V` being good by `CubeOK`): `eventually_remainder_transport`.
* `remainder_transport`, `eventually_remainder_transport`, `quadratic_transport`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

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
    (Y : retainedTripleFineSpace (S := G.T) hG Z)
    (hrem : G.τ.σ = 1 ∨ ∀ c : retainedTripleSetRows (S := G.T) Z,
      RemBox (SequenceAverages.hS G.T) G.T.mT G.T.k V (PairConcrete.aC G.T • Y.val) c.val.1.1
        (SequenceAverages.crd G.T c.val.1.1 (G.T.ef (initialFine G.T c.val))) 0) :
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
    G.remMap_near hq c.val hc hB Y.val _ (G.tF_box hq c.val hc hB Y.val) (hrem.imp id fun h => h c),
    G.Q_near hq Y.val c.val hc hB.1 hB.2]

/-- **The remainder is carried at the forms near `0`**, without a condition on the averages moved by the form. -/
theorem eventually_remainder_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')}
    (hrow : ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK V V' q ∧ G.NearB q c.val) :
    ∀ᶠ Y in 𝓝 (0 : retainedTripleFineSpace (S := G.T) hG Z),
      retainedTripleSetRemainder (S := G.T') Z' V' (spaceMap hG hZX hZZ Y).val =
        zRowMap (Z' := Z') (retainedTripleSetRemainder (S := G.T) Z V Y.val) := by
  by_cases hσ : G.τ.σ = 1
  · exact Eventually.of_forall fun Y => remainder_transport hG hZX hZZ hrow Y (Or.inl hσ)
  have hev : ∀ c : retainedTripleSetRows (S := G.T) Z, ∀ᶠ Y in 𝓝 (0 : retainedTripleFineSpace (S := G.T) hG Z),
      RemBox (SequenceAverages.hS G.T) G.T.mT G.T.k V (PairConcrete.aC G.T • Y.val) c.val.1.1
        (SequenceAverages.crd G.T c.val.1.1 (G.T.ef (initialFine G.T c.val))) 0 := by
    intro c
    obtain ⟨q, hq, hB⟩ := hrow c
    have hqn : (q.1 : ℕ) ≤ G.n := hq.2.2.1
    have hkT : c.val.1.1 ≤ G.T.k := c.val.property.1
    have h9 := G.hρB9 _ hqn
    have hrad : ((radL (SequenceAverages.hS G.T) c.val.1.1 0 : ℕ) : ℤ) ≤
        ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast G.radL_le_Pq1 hB.1
    have e1 : upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.val.1.1
        (SequenceAverages.crd G.T c.val.1.1 (G.T.ef (initialFine G.T c.val))) = initialFine G.T c.val :=
      upN_crd G.T c.val.1.1 hkT _ (G.lbond_inLat c.val)
    have h := eventually_remBox (hh := SequenceAverages.hS G.T) (m := G.T.mT) (k := G.T.k) V c.val.1.1 hkT
      (SequenceAverages.crd G.T c.val.1.1 (G.T.ef (initialFine G.T c.val))) 0 (fun v hv => by
        rw [e1]
        exact G.box_good hq hB.2 (ρ := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (Int.natCast_nonneg _)
          (by omega) hσ (fun l hl => G.radL_read_le (hl.trans_le hB.1)) hv
          (lbond_box_scale G.S G.hn G.mw G.hmw G.hC G.hMw (by have := G.hmw4; omega) c.val hv))
    have hc : Tendsto (fun Y : retainedTripleFineSpace (S := G.T) hG Z => PairConcrete.aC G.T • Y.val) (𝓝 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun Y : retainedTripleFineSpace (S := G.T) hG Z => PairConcrete.aC G.T • Y.val) 0 :=
        (continuous_subtype_val.const_smul (PairConcrete.aC G.T)).continuousAt
      have h2 := h1.tendsto
      simpa only [ZeroMemClass.coe_zero, smul_zero] using h2
    exact hc.eventually h
  filter_upwards [eventually_all.2 hev] with Y hY
  exact remainder_transport hG hZX hZZ hrow Y (Or.inr hY)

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
