module

public import CoreLean.GWK5
public import CoreLean.LocalUnitsStar

@[expose] public section

/-! # `lem:g-walks`: `K(h_□)G_□h_□` reads `𝐔` on `□̃⁵`

The commutator `K(h_□)` at a bond `(x, μ)` whose stencil meets `{h_□ ≠ 0}` reads the links within the distance `2` of `x`
and the averages `Q` at the layer bonds `c` whose boxes `X_c` contain `x`. Such an `x` lies within `¾Ma_j` of the centre
(`stencil_active_near`); the level of `c` is at most `j(x) + 1 ≤ j + 2` (`Xc_scale`, `sc_le_of_near10`), so `a_n ≤ Ma_j`
(`pow_a0_le_sM`), and the sites of `X_c` lie within `2a_n` of the initial site, which lies within `2a_n` of `x`
(`dist_Xc_le`): all within `(4 + ¾)Ma_j < 6Ma_j` of the centre, in `□̃⁵`. Hence `Q` at `c` reads `𝐔` on `□̃⁵`
(`Qseq_local_near5`, as `Qseq_local_near`), and `K(h_□)G_□h_□` reads `𝐔` on `□̃⁵` (`gwK_loc5`).
* `Qseq_local_near5`, `gwK_loc5`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- **`Q` at a layer bond whose box contains a site near the centre reads `𝐔` on `□̃⁵`.** -/
lemma Qseq_local_near5 {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) (c : SequenceIndex.LBond S)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2)
    (hxc : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1) (A : Form1 N (SequenceAverages.N0 S)) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c =
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U' A c := by
  have hs := sM_pos (S := S) q.1
  have hscx : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hscale : c.scale ≤ S.toDomSeq.sc x + 1 := SFBounds.Xc_scale S hRM (rowIndex_mem S c) hx
  have han := pow_a0_le_sM (S := S) (n := c.scale) (j := q.1) (by omega) hmM
  have hxi := dist_Xc_le c hx
  have hz5 : ∀ z, z ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 → z ∈ enl q 5 := fun z hz => by
    have hzi := dist_Xc_le c hz
    have t1 := dist_triangle (S.ef z) (S.ef (initialFine S c)) (S.ef x)
    have t2 := dist_triangle (S.ef z) (S.ef x) (cubeC hM hR (q := q))
    rw [dist_comm (S.ef (initialFine S c)) (S.ef x)] at t1
    show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  rw [SequenceAverages.Qseq_apply, SequenceAverages.Qseq_apply]
  have hcrd : crd S c.1.1 c.1.2.1 = crd S c.scale (S.ef (initialFine S c)) := by rw [ef_initialFine]; rfl
  rw [hcrd]
  exact SFLocality.Qcomp_local hnn U U' _ c.scale c.1.2.2 _
    (SFBounds.coneB_Xc S hnn (rowIndex_mem S c) fun ν z h1 h2 => hUU ν z (hz5 z h1) (hz5 _ h2))

/-- **(W2), locality of `K(h_□)G_□h_□` on `□̃⁵`.** -/
theorem gwK_loc5 {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    gwK hG hM hR hme heM hD U q = gwK hG hM hR hme heM hD U' q := by
  classical
  have hs := sM_pos (S := S) q.1
  have hnear5 : ∀ w, dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1 → w ∈ enl q 5 := fun w hw => by
    show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have hG' := vectorCubeGreen_locT hme heM hD hG hq he hRMT hnT U U' hUU
  refine LinearMap.ext fun J => ?_
  rw [gwK_eq_comm, gwK_eq_comm, hG']
  generalize vectorCubeGreen hM hR hme heM hD hG U' q (HL (hWDir S hM hR hD q) J) = v
  funext μ x
  by_cases ha : ∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0
  · obtain ⟨z, hz, h0⟩ := ha
    refine vcomm_congr_at hG (hn_of_mM S hmM) U U' _ v μ x (fun κ w hw => ?_) (fun c hc B => ?_)
    · have h1 := stencil_active_near hD hML hz h0 (w := w) (by omega)
      have h2 := stencil_active_near hD hML hz h0 (w := w + unit _ κ) (by
        have := dinf_add_unit_le S w x κ
        omega)
      exact hUU κ w (hnear5 w h1) (hnear5 _ h2)
    · have hxc := stencil_active_near hD hML hz h0 (w := x) (by rw [dinf_self'']; omega)
      have hx : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 := (Finset.mem_filter.1 hc).2.1
      exact Qseq_local_near5 hD hq hRMS hmM (hn_of_mM S hmM) hUU c hx hxc B
  · have h0 : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0 :=
      fun z hz => not_not.mp fun hh => ha ⟨z, hz, hh⟩
    rw [retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) U v μ x h0,
      retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) U' v μ x h0]

end WalkFamilies
end CoreLean

end
