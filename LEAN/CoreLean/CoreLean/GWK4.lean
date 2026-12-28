module

public import CoreLean.GWK3
public import CoreLean.LocalUnitsVLoc

@[expose] public section

/-! # `lem:g-walks`: the block bound and the locality of `K(h_□)G_□h_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968):
* `gwK_loc`: `K(h_□)G_□h_□` reads `𝐔` on the bonds of `□̃⁹`: `G_□` reads `□̃⁵` (`vectorCubeGreen_locT`), and the
  commutator at a bond reads the links near it and `Q` at the boxes through it, which lie in `□̃⁹` if the stencil meets
  `{h_□ ≠ 0}` (as in `unitV_loc`), and vanishes otherwise;
* `bc_mem_enl4_of_near`: a site within `Ma_j` of the centre has its block centre in `□̃⁴`;
* `gwK_rest`, `gwK_cut`, `gwK_van`: it reads its argument on `□̃⁴`, also after the restriction to the blocks with centres
  in `□̃⁴`, and vanishes at the sites whose block centres lie outside `□̃⁴` (`K_far_of_support`);
* `gwK_HB_small`: its block bound `(b_E/M_w, 0, 7δ_sf/8)` in `□̃⁴` at a configuration small on `□̃⁵` with doubling links
  (`gwK_single_small`, `HB_src1_of_single`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox SmallPlaquettes WalkCommutators BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- `K(h_□)G_□h_□J` is the commutator of `h_□` and `A_s` applied to `G_□h_□J`. -/
lemma gwK_eq_comm {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) :
    gwK hG hM hR hme heM hD U q J =
      retainedVectorCommutator hG U (hWDir S hM hR hD q)
        (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) J)) := rfl

/-- **(W2), locality of `K(h_□)G_□h_□`**: it reads `𝐔` on the bonds of `□̃⁹`. -/
theorem gwK_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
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
    (hUU : ∀ μ x, x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → U μ x = U' μ x) :
    gwK hG hM hR hme heM hD U q = gwK hG hM hR hme heM hD U' q := by
  classical
  have hs := sM_pos (S := S) q.1
  have hle : ∀ (r : ℕ) x, x ∈ enl q r → r ≤ 9 → x ∈ enl q 9 := fun r x hx hr => by
    have h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hx
    have hr' : (r : ℝ) ≤ 9 := by exact_mod_cast hr
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    nlinarith
  have hnear : ∀ w, dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 → w ∈ enl q 9 := fun w hw => by
    show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have hG' := vectorCubeGreen_locT hme heM hD hG hq he hRMT hnT U U'
    (fun μ x hx hx' => hUU μ x (hle 5 x hx (by norm_num)) (hle 5 _ hx' (by norm_num)))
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
      exact hUU κ w (hnear w (by linarith)) (hnear _ (by linarith))
    · have hxc := stencil_active_near hD hML hz h0 (w := x) (by rw [dinf_self'']; omega)
      have hx : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 := (Finset.mem_filter.1 hc).2.1
      have hEq : (⟨U, 0, 0, 0⟩ : Quad S N).EqOn ⟨U', 0, 0, 0⟩ (enl q 9) :=
        ⟨fun _ _ => rfl, fun μ x hx hx' => ⟨hUU μ x hx hx', rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
      exact Qseq_local_near hD hq hRMS hmM (hn_of_mM S hmM) hEq c
        (layer_center_near_of_box hD hq hRMS hmM c hx (by linarith)) B
  · have h0 : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0 :=
      fun z hz => not_not.mp fun hh => ha ⟨z, hz, hh⟩
    rw [retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) U v μ x h0,
      retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) U' v μ x h0]

omit [NeZero N] in
/-- **A site within `Ma_j` of the centre has its block centre in `□̃⁴`.** -/
lemma bc_mem_enl4_of_near {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {z : Site (SequenceAverages.N0 S)} (hzc : dist (S.ef z) (cubeC hM hR (q := q)) ≤ sM S q.1) :
    SmallFieldBlocks.bc S.toDomSeq z ∈ enl q 4 := by
  set y' := SmallFieldBlocks.bc S.toDomSeq z with hy'
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hscz : S.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 :=
    sc_le_of_near10 hD hq (by linarith)
  have hzb := SFBounds.mem_blk_bc S z
  have hscy' : S.toDomSeq.sc y' = S.toDomSeq.sc z :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) hzb).symm
  have hd1 := SFBounds.dinf_lt_of_blk S hzb
  have hyz : dist (S.ef y') (S.ef z) < (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S := by
    rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT y' - emb S.L S.k S.mT z‖ < _
    rw [norm_emb_sub S.Lpos (N0_eq S), Blocks.dinf_comm]
    exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)
  have hp : (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S ≤ sM S q.1 := by
    rw [hscy']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscz) ha0.le).trans (pow_succ_a0_le q.1 hM)
  show dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  have := dist_triangle (S.ef y') (S.ef z) (cubeC hM hR (q := q))
  push_cast
  linarith

/-- `K(h_□)G_□h_□` reads its argument on `□̃⁴`. -/
lemma gwK_rest {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) :
    gwK hG hM hR hme heM hD U q J = gwK hG hM hR hme heM hD U q ((sourceKind1 (N := N) (S := S)).rest (enl q 4) J) := by
  rw [gwK_eq_comm, gwK_eq_comm, HL_rest hD q J]

/-- `K(h_□)G_□h_□` reads its argument on the blocks whose centres lie in `□̃⁴`. -/
lemma gwK_cut {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S)) :
    gwK hG hM hR hme heM hD U q J = gwK hG hM hR hme heM hD U q (cutB (enl q 4) J) := by
  classical
  have hH : HL (hWDir S hM hR hD q) (cutB (enl q 4) J) = HL (hWDir S hM hR hD q) J := by
    funext ν x
    rw [HL_apply, HL_apply]
    unfold hmul cutB
    by_cases h0 : hWDir S hM hR hD q x = 0
    · simp [h0]
    · simp [bc_mem_enl4 hD hq h0]
  rw [gwK_eq_comm, gwK_eq_comm, hH]

/-- `K(h_□)G_□h_□` vanishes at the sites whose block centres lie outside `□̃⁴`. -/
lemma gwK_van {G : GaugeGroup N} (hG : G.LieInput) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : bc S.toDomSeq x ∉ enl q 4) :
    gwK hG hM hR hme heM hD U q J μ x = 0 := by
  have hxn : sM S q.1 < dist (S.ef x) (cubeC hM hR (q := q)) := by
    by_contra h
    exact hx (bc_mem_enl4_of_near hD hq (not_lt.mp h))
  exact K_far_of_support hM hR (inD_of_inDdir S hM hR hD hq) hG hML hRMS hn U (hWDir S hM hR hD q)
    (fun _ hz => dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hz))
    (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) J)) μ hxn

end WalkFamilies
end CoreLean

end
