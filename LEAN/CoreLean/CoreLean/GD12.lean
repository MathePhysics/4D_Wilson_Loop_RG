module

public import CoreLean.GD11

@[expose] public section

/-! # `lem:g-walks`: the restriction sets of (G8), (G10), (G11) and their distances

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9969, 9980, 9982). The restrictions of the products are to the points of `𝐁`
in `□` (`χ`, the sites within `Ma_j` of the centre), outside `□` (`1 - χ`), outside the support of `χ_□` (`1 - χ_□`, beyond
`2Ma_j`), and to a set `Y^h(□)` of points carrying the support of `𝒢_□J`. We take `Y^h(□)` the points of `𝐁` within
`⅞Ma_j` of the centre: `𝒢_□J` vanishes beyond `⅔Ma_j + a₀` (`gwG_zero_far`), and a block near `□` has a diameter at most
`L^{j+1}a₀ ≤ Ma_j/L²`, so every site where `𝒢_□J` may be nonzero lies in the block of a point of `Y^h(□)` when `L ≥ 4`.
The distances (`lem:cube-distance`(i), `cube_distance_i`): the points of `𝐁` in `□` and those beyond `2Ma_j` are
`Ma_j` apart, so `d ≥ M/L³`; the points outside `□` and those of `Y^h(□)` are `⅛Ma_j` apart, so `d ≥ M/(8L³)`. (The core
states `M_w/(4L³)` for the second, with `□_h` of `lem:cube-distance`(ii); any fixed fraction of `M_w/L³` gives the decay
of the constants in `M_w`.) The blocks of the points of `Y^h(□)` lie in `□̃⁴` (`blk_near3`).
* `YinC`, `YoutC`, `YhG`, `far_in_chi0`, `far_out_hG`, `YhG_blocks`, `gwG_YhG`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The points of `𝐁` in `□` (the support of `χ`). -/
def YinC (q : Cube S hM hR) : Set (Bp S) := {y | dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ sM S q.1}

/-- The points of `𝐁` outside `□` (the support of `1 - χ`). -/
def YoutC (q : Cube S hM hR) : Set (Bp S) := {y | ¬ dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ sM S q.1}

/-- The points of `𝐁` within `⅞Ma_j` of the centre, carrying the support of `𝒢_□J`. -/
def YhG (q : Cube S hM hR) : Set (Bp S) := {y | dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 7 / 8 * sM S q.1}

omit [NeZero N] in
/-- **The cube distance from a point near `□`**: `s Ma_j ≤ |x − y|` with `x` within `Ma_j` of the centre gives
`d(x, y) ≥ sM/L³`. -/
lemma far_of_near {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {x y : Fine} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1) (hd : s * sM S q.1 ≤ dist (S.ef x) (S.ef y)) :
    s * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF x y := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hsM := sM_pos (S := S) q.1
  have hscale : (S.toContSeq).D.scale (S.ef x) ≤ (q.1 : ℕ) + 1 := by
    rw [scale_ef]
    exact sc_le_of_near10 hD hq (by linarith)
  have hea : (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 = sM S q.1 := by
    rw [show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa q.1).symm]
    unfold sM
    push_cast
    ring
  have hMR : (S.L : ℝ) ^ S.mM ≤ (S.toContSeq).RM := by
    show (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    push_cast
    have : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
    nlinarith
  have hd1 : s * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 ≤ dist1 (S.ef x) (S.ef y) := by
    rw [mul_assoc, hea]
    exact hd.trans (dist_le_dist1 _ _)
  have hcd := (S.toContSeq).cube_distance_i hM0 hMR hs0 hs1 hscale hd1
  exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 hcd

omit [NeZero N] in
/-- **The points of `□` and those outside the support of `χ_□` are `M/L³` apart.** -/
lemma far_in_chi0 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y y' : Bp S} (hy : y ∈ YinC q)
    (hy' : WalkLocal.chiC hM hR (q := q) y'.1 = 0) :
    1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF y.1 y'.1 := by
  have hfar : ¬ dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by
    intro h
    unfold WalkLocal.chiC at hy'
    rw [if_pos h] at hy'
    exact one_ne_zero hy'
  have hyc : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ sM S q.1 := hy
  refine far_of_near hD hq one_pos le_rfl hyc ?_
  push_neg at hfar
  have := dist_triangle (S.ef y'.1) (S.ef y.1) (cubeC hM hR (q := q))
  rw [dist_comm (S.ef y'.1) (S.ef y.1)] at this
  linarith

omit [NeZero N] in
/-- **The points outside `□` and those of `Y^h(□)` are `M/(8L³)` apart.** -/
lemma far_out_hG {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y y' : Bp S} (hy : y ∈ YoutC q) (hy' : y' ∈ YhG q) :
    1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF y.1 y'.1 := by
  have hsM := sM_pos (S := S) q.1
  have hy'c : dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ 7 / 8 * sM S q.1 := hy'
  have hyc : ¬ dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ sM S q.1 := hy
  push_neg at hyc
  rw [S.dF_comm]
  refine far_of_near hD hq (by norm_num) (by norm_num) (by linarith) ?_
  have := dist_triangle (S.ef y.1) (S.ef y'.1) (cubeC hM hR (q := q))
  rw [dist_comm (S.ef y.1) (S.ef y'.1)] at this
  linarith

omit [NeZero N] in
/-- **The blocks of the points of `Y^h(□)` lie in `□̃⁴`.** -/
lemma YhG_blocks {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (y : Bp S) (hy : y ∈ YhG q) :
    (blockOf y : Set Fine) ⊆ enl q (0 + 4) := by
  intro x hx
  have hsM := sM_pos (S := S) q.1
  have hy'c : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 7 / 8 * sM S q.1 := hy
  have h3 := WalkLocal.blk_near3 hM hR (inD_of_inDdir S hM hR hD hq) (by linarith) hx
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((0 + 4 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  linarith

section Support

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
  {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- **`𝒢_□J` is supported in the blocks of the points of `Y^h(□)`** (`3 ≤ m_M`, `L ≥ 4`). -/
lemma gwG_YhG (hM3 : 3 ≤ S.mM) (hL4 : 4 ≤ S.L) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (J : Form1 N (SequenceAverages.N0 S)) {x : Fine} (hx : gwG hG hM hR hme heM hD U q J x ≠ 0) :
    x ∈ ⋃ y ∈ YhG q, (blockOf y : Set Fine) := by
  have hsM := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL : (4 : ℝ) ≤ S.L := by exact_mod_cast hL4
  have hnear : dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 + SequenceAverages.a0 S := by
    by_contra h
    push_neg at h
    exact hx (gwG_zero_far hme heM hD hG U q J h)
  have h3 := pow_succ_a0_le3 S q.1 hM3
  have hpow1 : (1 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := one_le_pow₀ (by linarith)
  have hP : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S ≤ sM S q.1 / 16 := by
    have hL2 : (16 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
    have hpos : 0 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S := by positivity
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have ha0le : SequenceAverages.a0 S ≤ sM S q.1 / 16 := by
    refine le_trans ?_ hP
    nlinarith
  have hxy : x ∈ blockOf (bcB S x) := mem_blockOf_bcB x
  refine Set.mem_biUnion (x := bcB S x) ?_ hxy
  show dist (S.ef (bcB S x).1) (cubeC hM hR (q := q)) ≤ 7 / 8 * sM S q.1
  have hd := dist_blk_le hxy
  have hsc : (S.toDomSeq).sc (bcB S x).1 = (S.toDomSeq).sc x := (sc_of_mem_blk S (bcB S x).2 hxy).symm
  have hscx : (S.toDomSeq).sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hblk : (S.L : ℝ) ^ (S.toDomSeq).sc (bcB S x).1 * eta S.L S.k ≤
      (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S := by
    rw [hsc, show eta S.L S.k = SequenceAverages.a0 S from rfl]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hscx) ha0.le
  have htri := dist_triangle (S.ef (bcB S x).1) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm (S.ef (bcB S x).1) (S.ef x)] at htri
  linarith

end Support

end WalkFamilies
end CoreLean

end
