import CoreLean.GWK8

/-! # `lem:g-walks`: `P_{□,1}(h_□)G_□h_□` reads `□̃⁴` and vanishes off `□̃⁶`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). With `Q = DP_□D^*` the projection of the local
sequence, `P_{□,1}(h_□)G_□h_□J = Q(h_□V) - h_□QV`, `V = G_□h_□J` (`gwC_eq`). It reads `J` through `h_□J`, hence on `□̃⁴`
and on the blocks whose centres lie in `□̃⁴ ⊆ □̃⁶` (`gwC_rest`, `gwC_cut`). The values of `Q` vanish at the bonds both of
whose ends lie outside the Dirichlet domain `Ω_D^□` of the local sequence (`vectorDirichletDP_zero`), whose neighbourhood
lies in `□̃⁵` (`nearD_cubeDir_mem`), and a site of `□̃⁵` has its block centre in `□̃⁶` (`bc_mem_enl6_of_enl5`): the term
vanishes at the sites whose block centres lie outside `□̃⁶` (`gwC_van`).
* `gwC_eq`, `bc_mem_enl6_of_enl5`, `gwC_rest`, `gwC_cut`, `gwC_van`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

/-- `P_{□,1}(h_□)G_□h_□J = Q(h_□V) - h_□QV` with `V = G_□h_□J` and `Q = DP_□D^*`. -/
lemma gwC_eq {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) :
    gwC hG hM hR hme heM hD U q J =
      gwQ hG hM hR hme heM hD U q
          (HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) J))) -
        HL (hWDir S hM hR hD q) (gwQ hG hM hR hme heM hD U q
          (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) J))) := rfl

/-- At a cube of `𝒟`, `Q = DP_□D^*` of the local sequence. -/
lemma gwQ_apply {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (w : Form1 N (SequenceAverages.N0 S)) :
    gwQ hG hM hR hme heM hD U q w = vectorDirichletDP hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
      (scalarCubeDir (S := S) hM hR hme heM hD q) w := by
  unfold gwQ
  exact congrArg (fun f : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) => f w) (dite_eq_left hq)

omit [NeZero N] in
/-- **A site of `□̃⁵` has its block centre in `□̃⁶`.** -/
lemma bc_mem_enl6_of_enl5 {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {z : Site (SequenceAverages.N0 S)} (hz : z ∈ enl q 5) :
    SmallFieldBlocks.bc S.toDomSeq z ∈ enl q 6 := by
  set y' := SmallFieldBlocks.bc S.toDomSeq z with hy'
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hzc : dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1 := hz
  push_cast at hzc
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
  show dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1
  have := dist_triangle (S.ef y') (S.ef z) (cubeC hM hR (q := q))
  push_cast
  linarith

omit [NeZero N] in
/-- A site of `□̃⁴` lies in `□̃⁶`. -/
lemma enl4_sub_enl6 {q : Cube S hM hR} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q 4) : x ∈ enl q 6 :=
  tcube_mono S q.1 _ (by norm_num : 4 ≤ 6) hx

omit [NeZero N] in
/-- `h_□` reads its argument on `□̃⁶`. -/
lemma HL_rest6 (q : Cube S hM hR) (J : Form1 N (SequenceAverages.N0 S)) :
    HL (hWDir S hM hR hD q) ((sourceKind1 (N := N) (S := S)).rest (enl q 6) J) = HL (hWDir S hM hR hD q) J := by
  classical
  funext ν x
  rw [HL_apply, HL_apply]
  unfold hmul
  change ((hWDir S hM hR hD q x : ℝ) : ℂ) • (if x ∈ enl q 6 then J ν x else 0) = ((hWDir S hM hR hD q x : ℝ) : ℂ) • J ν x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · simp [h0]
  · rw [if_pos (enl4_sub_enl6 (mem_enl4_of_hW hM hR hD q h0))]

/-- `P_{□,1}(h_□)G_□h_□` reads its argument on `□̃⁶`. -/
lemma gwC_rest {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) :
    gwC hG hM hR hme heM hD U q J = gwC hG hM hR hme heM hD U q ((sourceKind1 (N := N) (S := S)).rest (enl q 6) J) := by
  rw [gwC_eq hme heM hD hG U q, gwC_eq hme heM hD hG U q, HL_rest6 hD q J]

/-- `P_{□,1}(h_□)G_□h_□` reads its argument on the blocks whose centres lie in `□̃⁶`. -/
lemma gwC_cut {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S)) :
    gwC hG hM hR hme heM hD U q J = gwC hG hM hR hme heM hD U q (cutB (enl q 6) J) := by
  classical
  have hH : HL (hWDir S hM hR hD q) (cutB (enl q 6) J) = HL (hWDir S hM hR hD q) J := by
    funext ν x
    rw [HL_apply, HL_apply]
    unfold hmul cutB
    by_cases h0 : hWDir S hM hR hD q x = 0
    · simp [h0]
    · simp [enl4_sub_enl6 (bc_mem_enl4 hD hq h0)]
  rw [gwC_eq hme heM hD hG U q, gwC_eq hme heM hD hG U q, hH]

/-- `P_{□,1}(h_□)G_□h_□` vanishes at the sites whose block centres lie outside `□̃⁶`. -/
lemma gwC_van {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : bc S.toDomSeq x ∉ enl q 6) :
    gwC hG hM hR hme heM hD U q J μ x = 0 := by
  have hx5 : x ∉ enl q 5 := fun h => hx (bc_mem_enl6_of_enl5 hD hq h)
  have hxC : x ∉ scalarCubeDir (S := S) hM hR hme heM hD q := fun h =>
    hx5 (nearD_cubeDir_mem hme heM hD hq S (mem_nearD_of_mem h) (by rw [dinf_self'']; omega))
  have hxC' : x + unit _ μ ∉ scalarCubeDir (S := S) hM hR hme heM hD q := fun h =>
    hx5 (nearD_cubeDir_mem hme heM hD hq S (mem_nearD_of_mem h) (by rw [Blocks.dinf_comm]; exact (dinf_add_unit x μ).trans (by norm_num)))
  have h0 : hWDir S hM hR hD q x = 0 := by
    by_contra h
    exact hx (enl4_sub_enl6 (bc_mem_enl4 hD hq h))
  rw [gwC_eq hme heM hD hG U q]
  change gwQ hG hM hR hme heM hD U q _ μ x - ((hWDir S hM hR hD q x : ℝ) : ℂ) • gwQ hG hM hR hme heM hD U q _ μ x = 0
  rw [gwQ_apply hme heM hD hG U hq, h0]
  have hz := vectorDirichletDP_zero hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
    (scalarCubeDir (S := S) hM hR hme heM hD q)
    (HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) J))) μ x hxC hxC'
  simp only [Complex.ofReal_zero, zero_smul, sub_zero]
  exact hz

end WalkFamilies
end CoreLean

end
