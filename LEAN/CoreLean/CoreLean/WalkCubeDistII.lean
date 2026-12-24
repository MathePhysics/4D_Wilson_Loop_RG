/-
`lem:cube-distance`(ii) of BALABAN_CORE.tex on the fine model, in the form of the hypothesis `hinner` of
`lem:projection-difference`(iii): a point `y'` of `𝐁` within the distance `¾Ma_j` of the centre `c` of `□` (the points
whose block meets `□_h` are such points) has `d(z, y') ≥ M/(4L³)` for every site `z` outside `□`.

The `ℓ^∞`-distance of `y'` from `z` exceeds `¼Ma_j`, so its `ℓ¹`-distance does, the scale of `y'` is at most `j + 1`
(`sc_le_of_near`), and `cube_distance_i` with `s = ¼` gives the bound.

* `hinner_of`.
-/
module

public import CoreLean.WalkCubeDistF
public import CoreLean.WalkFBound
public import CoreLean.WalkProjDiffBB

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q)

include hq in
/-- **`lem:cube-distance`(ii) on the fine model**: `d(z, y') ≥ M/(4L³)` for `y'` within `¾Ma_j` of the centre and `z`
outside `□`. -/
theorem hinner_of (hR1 : 1 ≤ S.R) {y' : Site (SequenceAverages.N0 S)}
    (hy' : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1) (z : Site (SequenceAverages.N0 S))
    (hz : inC hM hR (q := q) z = 0) :
    (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3) ≤ S.dF z y' := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hs := sM_pos (S := S) q.1
  have hMR : (S.L : ℝ) ^ S.mM ≤ (S.toContSeq).RM := by
    show (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    push_cast
    have : (1 : ℝ) ≤ S.R := by exact_mod_cast hR1
    nlinarith
  -- `z` lies outside `□`
  have hzf : sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q)) := by
    by_contra h
    push_neg at h
    have : inC hM hR (q := q) z = 1 := by unfold inC; rw [if_pos h]
    rw [this] at hz
    exact one_ne_zero hz
  -- the `ℓ¹`-distance of `y'` from `z` is at least `¼Ma_j`
  have hd1 : 1 / 4 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 ≤ dist1 (S.ef y') (S.ef z) := by
    have htri := dist_triangle (S.ef z) (S.ef y') (cubeC hM hR (q := q))
    have h1 : sM S q.1 / 4 ≤ dist (S.ef y') (S.ef z) := by rw [dist_comm]; linarith
    have e : 1 / 4 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 = sM S q.1 / 4 := by
      rw [show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa q.1).symm]
      unfold sM; push_cast; ring
    rw [e]
    exact h1.trans (dist_le_dist1 _ _)
  have hscale : (S.toContSeq).D.scale (S.ef y') ≤ (q.1 : ℕ) + 1 := by
    rw [scale_ef]; exact sc_le_of_near hM hR hq (by linarith)
  have h1 := (S.toContSeq).cube_distance_i hM0 hMR (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hscale hd1
  rw [wdist_comm] at h1
  rw [ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)] at h1
  show _ ≤ (wdist (S.toContSeq).D (S.ef z) (S.ef y')).toReal
  refine le_of_eq_of_le ?_ h1
  rw [show ((S.toContSeq).L : ℝ) = S.L from rfl]
  ring

end WalkLocal
end CoreLean

end
