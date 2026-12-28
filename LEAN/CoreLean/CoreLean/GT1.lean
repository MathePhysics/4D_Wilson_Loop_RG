module

public import CoreLean.GV4
public import CoreLean.WalkProjIIIT5

@[expose] public section

/-! # `lem:g-walks`: the inner points of `𝒢_□J` and their distance to the points outside `□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), `𝒯⁵_□`: "the local part of the proof of
Lemma `projection-difference`(iii) … bounds its operator on a `0`-form `g` supported in a block meeting `□_h`". The
blocks on which `𝒢_□J` does not vanish have their centres within `⅞M_wa_j` of the centre of `□` (`gwG_piece_inner`:
the support of `𝒢_□J` lies within `⅔M_wa_j + a₀` of it, and a block of the scale at most `j + 1` has the radius
`L^{j+1}a₀ ≤ M_wa_j/L²`, `pow_succ_a0_le3`). The points outside `□` lie at the distance `d ≥ M_w/(8L³)` from them
(`dF_far_frac`, the cube distance with the fraction `s` of `M_wa_j`, as `dF_far_in`; `inner_far`).
* `pow_succ_a0_le3`, `gwG_piece_inner`, `dF_far_frac`, `inF8`, `inF8_near`, `inner_far`, `blkI_inF8_gwG`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)

omit [NeZero N] in
/-- `L^{j+1}a₀L² ≤ M_wa_j` when `m_M ≥ 3`. -/
lemma pow_succ_a0_le3 (S : SeqDom) (j : ℕ) (hM3 : 3 ≤ S.mM) :
    (S.L : ℝ) ^ (j + 1) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2 ≤ sM S j := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hsp : sM S j = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) := rfl
  rw [hsp]
  push_cast
  have h3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1 hM3
  have e1 : (S.L : ℝ) ^ (j + 1) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2 =
      (S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **The blocks on which `𝒢_□J` does not vanish have their centres within `⅞M_wa_j` of the centre of `□`.** -/
lemma gwG_piece_inner (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S))
    (y₂ : Bp S) (h : blockPiece (gwG hG hM hR hme heM hD U q J) y₂ ≠ 0) :
    dist (S.ef y₂.1) (cubeC hM hR (q := q)) ≤ 7 / 8 * sM S q.1 := by
  obtain ⟨x, hx⟩ : ∃ x, blockPiece (gwG hG hM hR hme heM hD U q J) y₂ x ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h (funext hc)
  have hxB : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y₂.1) y₂.1 := by
    by_contra hn
    exact hx (blockPiece_of_not_mem _ y₂ hn)
  have hgx : gwG hG hM hR hme heM hD U q J x ≠ 0 := by
    simpa [blockPiece, if_pos hxB] using hx
  have hs := sM_pos (S := S) q.1
  have h12 := a0_le_sM (S := S) q.1 hM
  have hxc : dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 + SequenceAverages.a0 S := by
    by_contra hc
    push_neg at hc
    exact hgx (gwG_zero_far hme heM hD hG U q J hc)
  have hscx : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hb : bc S.toDomSeq x = y₂.1 := bc_of_mem_blk S.toDomSeq y₂.2 hxB
  have hd := dist_bc_lt S x
  rw [hb] at hd
  have hp3 := pow_succ_a0_le3 S q.1 hM3
  have ha0 := SequenceAverages.a0_pos S
  have hp : (S.L : ℝ) ^ S.toDomSeq.sc x * SequenceAverages.a0 S ≤
      (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscx) ha0.le
  have hL9 : (9 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
  have hpos : 0 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S := by positivity
  have h9 : 9 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S) ≤ sM S q.1 := by
    have := mul_le_mul_of_nonneg_left hL9 hpos
    linarith
  have := dist_triangle (S.ef y₂.1) (S.ef x) (cubeC hM hR (q := q))
  linarith

omit [NeZero N] in
/-- **The cube distance with a fraction `s` of `M_wa_j`**: `sM_w/L³ ≤ d(y, z)` when `z` has the scale at most `j + 1`
and `|z − y| ≥ sM_wa_j`. -/
theorem dF_far_frac {q : Cube S hM hR} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {y z : Fine}
    (hsc : (S.toDomSeq).sc z ≤ (q.1 : ℕ) + 1) (hd : s * sM S q.1 ≤ dist (S.ef z) (S.ef y)) :
    s * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF y z := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hMR : (S.L : ℝ) ^ S.mM ≤ (S.toContSeq).RM := by
    show (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    push_cast
    have : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
    nlinarith
  have hd1 : s * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 ≤ dist1 (S.ef z) (S.ef y) := by
    have e : s * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 = s * sM S q.1 := by
      rw [show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa q.1).symm]
      unfold sM; push_cast; ring
    rw [e]
    exact hd.trans (dist_le_dist1 _ _)
  have hscale : (S.toContSeq).D.scale (S.ef z) ≤ (q.1 : ℕ) + 1 := by rw [scale_ef]; exact hsc
  have h1 := (S.toContSeq).cube_distance_i hM0 hMR hs0 hs1 hscale hd1
  rw [S.dF_comm]
  show _ ≤ (wdist (S.toContSeq).D (S.ef z) (S.ef y)).toReal
  exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 h1

open scoped Classical in
omit [NeZero N] in
/-- The points of `𝐁` within `⅞M_wa_j` of the centre of `□`. -/
def inF8 (q : Cube S hM hR) : Finset (Bp S) :=
  Finset.univ.filter fun y => dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 7 / 8 * sM S q.1

omit [NeZero N] in
lemma inF8_near (q : Cube S hM hR) : NearPts hM hR (q := q) (inF8 q) := fun y hy => by
  have hs := sM_pos (S := S) q.1
  have := (Finset.mem_filter.1 hy).2
  linarith

omit [NeZero N] in
/-- **The points outside `□` lie at the distance at least `M_w/(8L³)` from the points of `inF8`.** -/
lemma inner_far {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    ∀ y' ∈ inF8 q, ∀ z : Fine, inC hM hR (q := q) z = 0 →
      1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF z y'.1 := by
  intro y' hy' z hz
  have hs := sM_pos (S := S) q.1
  have hy'c := (Finset.mem_filter.1 hy').2
  have hzc : sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q)) := by
    unfold inC at hz
    by_contra h
    push_neg at h
    rw [if_pos h] at hz
    exact one_ne_zero hz
  have hsc : (S.toDomSeq).sc y'.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  refine dF_far_frac (by norm_num) (by norm_num) hsc ?_
  have h1 := dist_triangle (S.ef z) (S.ef y'.1) (cubeC hM hR (q := q))
  have h2 : dist (S.ef y'.1) (S.ef z) = dist (S.ef z) (S.ef y'.1) := dist_comm _ _
  linarith

open scoped Classical in
/-- **`𝒢_□J` is its own restriction to the blocks of `inF8`.** -/
lemma blkI_inF8_gwG (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S)) :
    hmul (blkI S (inF8 q)) (gwG hG hM hR hme heM hD U q J) = gwG hG hM hR hme heM hD U q J := by
  funext x
  show ((blkI S (inF8 q) x : ℝ) : ℂ) • gwG hG hM hR hme heM hD U q J x = gwG hG hM hR hme heM hD U q J x
  by_cases h0 : gwG hG hM hR hme heM hD U q J x = 0
  · rw [h0, smul_zero]
  · set y₂ : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hP : blockPiece (gwG hG hM hR hme heM hD U q J) y₂ ≠ 0 := by
      intro hP
      have := congrFun hP x
      simp only [blockPiece, Pi.zero_apply] at this
      rw [if_pos (SFBounds.mem_blk_bc S x)] at this
      exact h0 this
    have hin : y₂ ∈ inF8 q :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, gwG_piece_inner hme heM hD hM3 hG U hq J y₂ hP⟩
    unfold blkI
    rw [if_pos hin]
    simp

end WalkFamilies
end CoreLean

end
