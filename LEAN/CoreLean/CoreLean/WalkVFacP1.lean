/-
The variation of `h_□` along the weighted distance (BALABAN_CORE.tex, the term `P_{□,1}(h_□)v` of the factor `V_□`:
"a site `z'` … has `|h_□(z') - h_□(x)| ≤ m_hLa_j(d_□(z, y) + 5)`"), on the fine model: by `lem:partition-of-unity`(ii)
(`hW_lip`), `|h_□(z) - h_□(x)| ≤ C_h|z - x|/(Ma_j)`, and a point `x` near the centre has the scale at most `j + 1`, so
that along a path of a weighted length less than `r` from it the `ℓ¹`-length is less than `a_{j+2}L^{r/(RM)}r`
(`dist1_lt_of_wdist_lt`, `lem:distance`(ii)); hence `|h_□(z) - h_□(x)| ≤ C_hL²M^{-1}L^{r/(RM)}r` for `d(x, z) < r`.

* `hW_diff_dF`.
-/
module

public import CoreLean.WalkFBound
public import CoreLean.WalkLocalValue
public import CoreLean.SFShellDecay
public import CoreLean.SummationMeasure

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds WalkBridge PartitionUnity

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q)

include hq in
/-- A Lipschitz cutoff varies along the weighted distance by the local scale bound. -/
theorem walk_cutoff_diff_dF (hR1 : 1 ≤ S.R) {C : ℝ}
    (h : Site (SequenceAverages.N0 S) → ℝ)
    (hLip : ∀ z x, |h z - h x| ≤
      (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
        ((Blocks.dinf z x : ℝ) * eta S.L S.k))
    {x z : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1) {r : ℝ}
    (hr : S.dF x z < r) :
    |h z - h x| ≤
      (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
        ((S.L : ℝ) ^ (r / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * r) := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have heta := eta_pos (k := S.k) S.Lpos
  have hRM : (0 : ℝ) < (S.toContSeq).RM := by
    show (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    have : 0 < S.R * S.L ^ S.mM := Nat.mul_pos (by omega) (pow_pos S.Lpos _)
    exact_mod_cast this
  have hCh : 0 ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have h1 := hLip z x
  have he : (Blocks.dinf z x : ℝ) * eta S.L S.k = ‖S.ef z - S.ef x‖ :=
    (norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) z x).symm
  have h2 : ‖S.ef z - S.ef x‖ ≤ dist1 (S.ef z) (S.ef x) := S.norm_le_dist1 _ _
  have hnot : S.ef x ∉ (S.toContSeq).Ω ((q.1 : ℕ) + 1 + 1) := fun h => by
    rw [S.toContSeq_Ω] at h
    have h' := ((S.toDomSeq).mem_iff x _).1 (S.mem_toDomSeq_Ω.2 h)
    have := sc_le_of_near hM hR hq hx
    omega
  have hw : wdist (S.toContSeq).D (S.ef x) (S.ef z) < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (wdist_ne_top _ _ _)).2 hr
  have h3 := (S.toContSeq).dist1_lt_of_wdist_lt hRM hnot hw
  have ha : (S.toContSeq).a ((q.1 : ℕ) + 1 + 1) = (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := by
    rw [show (S.toContSeq).a ((q.1 : ℕ) + 1 + 1) = sp S.L S.k ((q.1 : ℕ) + 1 + 1) from (S.sp_eq_aa _).symm]
    unfold sp; ring
  have hs : (WalkBridge.toScales S hM hR).s q.1 = (S.L : ℝ) ^ S.mM * sp S.L S.k q.1 := by
    show ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 = _; push_cast; ring
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos _
  have hdist1 : dist1 (S.ef z) (S.ef x) ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 *
      ((S.L : ℝ) ^ (r / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * r) := by
    have := h3.le
    rw [ha] at this
    refine this.trans (le_of_eq ?_)
    show _ = (S.L : ℝ) ^ 2 * sp S.L S.k q.1 * ((S.L : ℝ) ^ (r / (S.toContSeq).RM) * r)
    rw [show ((S.toContSeq).L : ℝ) = S.L from rfl]
    ring
  refine h1.trans ?_
  rw [he, hs]
  calc (776 * max C 3 * S.L + 3) / ((S.L : ℝ) ^ S.mM * sp S.L S.k q.1) * ‖S.ef z - S.ef x‖
      ≤ (776 * max C 3 * S.L + 3) / ((S.L : ℝ) ^ S.mM * sp S.L S.k q.1) *
        ((S.L : ℝ) ^ 2 * sp S.L S.k q.1 * ((S.L : ℝ) ^ (r / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * r)) := by
        gcongr; exact h2.trans hdist1
    _ = _ := by field_simp

include hq in
/-- **The variation of `h_□` along the weighted distance** from a point near the centre. -/
theorem hW_diff_dF (hR1 : 1 ≤ S.R) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    {x z : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1) {r : ℝ}
    (hr : S.dF x z < r) :
    |hW S hM hR q z - hW S hM hR q x| ≤
      (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
        ((S.L : ℝ) ^ (r / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * r) :=
  walk_cutoff_diff_dF hM hR hq hR1 (hW S hM hR q) (hW_lip S hM hR hC0 hC q) hx hr

end WalkLocal
end CoreLean

end
