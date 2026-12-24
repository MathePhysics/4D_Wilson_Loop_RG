module

public import CoreLean.SBW46

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the distance of the first part of `R_C`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944): the first sum
`(1 - χ_□)Q'G'G'𝒬_□` is expanded "with `S = 4`, the restrictions `1_{Y_0} = 1 - χ_□` and `1_{Y_3}` to the points of `𝐁`
in `□`, … and `D = M_w/L³`", by `lem:cube-distance`(i). Here `χ_□` is the indicator of the sites within `2M_wa_j` of the
centre of `□` (`chiC`), and `𝒬_□` reads the data where `h_□ ≠ 0`, within `(2/3)M_wa_j` of the centre (`dist_lt_of_hW_ne`).
For `x` outside the support of `χ_□` and `y'` with `h_□(y') ≠ 0`, `|x - y'|₁ ≥ |x - y'|_∞ ≥ (4/3)M_wa_j ≥ M_wa_j`, and
`lem:cube-distance`(i) with `s = 1` (`cube_distance_i`; the scale of `y'` is at most `j + 1` by `sc_le_of_near10`)
gives `d(x, y') ≥ M_w/L³`.
* `far_chi`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity WalkLocal

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **`lem:cube-distance`(i) for the first part of `R_C`**: a site outside the support of `χ_□` and a site where
`h_□ ≠ 0` have the weighted distance at least `M_w/L³`. -/
theorem far_chi (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {x y' : Site (SequenceAverages.N0 S)} (hx : ¬ dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1)
    (hy' : hWDir S hM hR hD q y' ≠ 0) :
    (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF x y' := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hsM := sM_pos (S := S) q.1
  have hy'c : dist (S.ef y') (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 :=
    dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hy')
  have hscale : (S.toContSeq).D.scale (S.ef y') ≤ (q.1 : ℕ) + 1 := by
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
  have htri : dist (S.ef x) (cubeC hM hR (q := q)) ≤
      dist (S.ef y') (S.ef x) + dist (S.ef y') (cubeC hM hR (q := q)) := by
    rw [dist_comm (S.ef y') (S.ef x)]
    exact dist_triangle _ _ _
  have hd : 1 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 ≤ dist1 (S.ef y') (S.ef x) := by
    rw [one_mul, hea]
    have := dist_le_dist1 (S.ef y') (S.ef x)
    push_neg at hx
    linarith
  have hcd := (S.toContSeq).cube_distance_i hM0 hMR one_pos le_rfl hscale hd
  have hcd' : 1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF y' x :=
    (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 hcd
  rw [one_mul, S.dF_comm] at hcd'
  exact hcd'

end WalkFamilies
end CoreLean

end
