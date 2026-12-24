/-
`lem:cube-distance`(i) of BALABAN_CORE.tex on the fine model: for a point `y'` of the scale at most `j + 1` within the
distance `2Ma_j` of a point `c` (in `□̃^1` for the cube of the centre `c`) and a point `y''` of `𝐁` whose block has a site
at a distance of more than `3Ma_j` from `c` (outside `□̃^2`), `d(y'', y') ≥ M/L³ - 2`, with `M = L^{m_M}`.

The `ℓ^∞`-distance of `y'` from that site exceeds `Ma_j`, so its `ℓ¹`-distance does, and `cube_distance_i` (with `s = 1`)
gives `d(y', z) ≥ M/L³`; the site is at a weighted distance of at most `2` from `y''` (`wdist_block_le`).

* `dist_le_dist1`, `dF_far_cube`.
-/
module

public import CoreLean.WalkZBound
public import CoreLean.CubeDistance2
public import CoreLean.SFIMSBounds

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds

/-- The `ℓ^∞`-distance of the torus is at most the `ℓ¹`-distance. -/
lemma dist_le_dist1 {p : ℝ} [Fact (0 < p)] (z z' : Tor p) : dist z z' ≤ dist1 z z' := by
  refine (dist_pi_le_iff (dist1_nonneg z z')).2 fun ν => ?_
  rw [dist_eq_norm]
  exact CoreLean.ParamWalks.norm_le_dist1 z z' ν

/-- **`lem:cube-distance`(i) on the fine model.** -/
theorem dF_far_cube {S : SeqDom} (hR1 : 1 ≤ S.R) {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {y' y'' z : Site (SequenceAverages.N0 S)} (hsc : (S.toDomSeq).sc y' ≤ j + 1)
    (hy' : dist (S.ef y') c ≤ 2 * sM S j) (hy'' : y'' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y'') y'') (hzf : 3 * sM S j < dist (S.ef z) c) :
    (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2 ≤ S.dF y'' y' := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hMR : (S.L : ℝ) ^ S.mM ≤ (S.toContSeq).RM := by
    show (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    push_cast
    have : (1 : ℝ) ≤ S.R := by exact_mod_cast hR1
    nlinarith
  -- the `ℓ¹`-distance of `y'` from `z` is at least `Ma_j`
  have hd1 : 1 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a j ≤ dist1 (S.ef y') (S.ef z) := by
    have htri := dist_triangle (S.ef z) (S.ef y') c
    have h1 : sM S j ≤ dist (S.ef y') (S.ef z) := by rw [dist_comm]; linarith
    have e : 1 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a j = sM S j := by
      rw [show (S.toContSeq).a j = sp S.L S.k j from (S.sp_eq_aa j).symm]
      unfold sM; push_cast; ring
    rw [e]
    exact h1.trans (dist_le_dist1 _ _)
  have hscale : (S.toContSeq).D.scale (S.ef y') ≤ j + 1 := by rw [scale_ef]; exact hsc
  have h1 := (S.toContSeq).cube_distance_i hM0 hMR one_pos le_rfl hscale hd1
  have h2 := S.wdist_block_le hy'' hz
  have h3 : wdist (S.toContSeq).D (S.ef y') (S.ef z) ≤
      wdist (S.toContSeq).D (S.ef y'') (S.ef y') + wdist (S.toContSeq).D (S.ef y'') (S.ef z) := by
    rw [wdist_comm (S.toContSeq).D (S.ef y'') (S.ef y')]
    exact wdist_triangle (S.toContSeq).D (S.ef y') (S.ef y'') (S.ef z)
  have h4 : ENNReal.ofReal (1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) ≤
      wdist (S.toContSeq).D (S.ef y'') (S.ef y') + ENNReal.ofReal 2 :=
    h1.trans (h3.trans (add_le_add le_rfl h2))
  have hne : wdist (S.toContSeq).D (S.ef y'') (S.ef y') + ENNReal.ofReal 2 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨wdist_ne_top _ _ _, ENNReal.ofReal_ne_top⟩
  rw [ENNReal.ofReal_le_iff_le_toReal hne, ENNReal.toReal_add (wdist_ne_top _ _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num), one_mul] at h4
  show _ ≤ (wdist (S.toContSeq).D (S.ef y'') (S.ef y')).toReal
  linarith

end WalkLocal
end CoreLean

end
