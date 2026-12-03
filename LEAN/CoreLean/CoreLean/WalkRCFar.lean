/-
The first part of the remainder `R_C` of the block inverse (BALABAN_CORE.tex, the proof of the statements of `thm:walks`
on the block inverse: "for the first, `(1 - χ_□)Q'G'^2Q'^*·h_□C_□h_□`, the intermediate points lie in `□` and the point
`y` outside `□̃^1`, so that the distance … is at least `max{M/L³, d(y, y')}`"), on the fine model:

* `dF_far_near`: a point beyond `2Ma_j` from the centre and a point where `h_□` does not vanish are at the weighted distance
  at least `M/L³`;
* `hCh_kernel_pts`: the kernel of `h_□C'_□h_□` with the inputs in `ptsB(□)`;
* `farF`, `nearF`; `hCh_BB_near`: the block bound of `h_□C'_□h_□` from `ptsB(□)` to the support of `h_□`;
* `RC_far`: the far part `(1 - χ_□)Xh_□C'_□h_□`.
-/
import CoreLean.TacticBase
import CoreLean.WalkXConcrete
import CoreLean.SFPosBlock

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- **A point beyond `2Ma_j` and a point of the support of `h_□` are at the weighted distance at least `M/L³`.** -/
theorem dF_far_near {y z : Site (SequenceAverages.N0 S)} (hy : 2 * sM S q.1 < dist (S.ef y) (cubeC hM hR (q := q)))
    (hz : hW S hM hR q z ≠ 0) : (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF y z := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hs := sM_pos (S := S) q.1
  have hd := dist_lt_of_hW_ne hM hR (q := q) hz
  have hMR : (S.L : ℝ) ^ S.mM ≤ (S.toContSeq).RM := by
    show (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    push_cast
    have : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
    nlinarith
  have hsc : (S.toDomSeq).sc z ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
  have hd1 : 1 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 ≤ dist1 (S.ef z) (S.ef y) := by
    have htri := dist_triangle (S.ef y) (S.ef z) (cubeC hM hR (q := q))
    have h1 : sM S q.1 ≤ dist (S.ef z) (S.ef y) := by rw [dist_comm]; linarith
    have e : 1 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 = sM S q.1 := by
      rw [show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa q.1).symm]
      unfold sM; push_cast; ring
    rw [e]
    exact h1.trans (dist_le_dist1 _ _)
  have hscale : (S.toContSeq).D.scale (S.ef z) ≤ (q.1 : ℕ) + 1 := by rw [scale_ef]; exact hsc
  have h1 := (S.toContSeq).cube_distance_i hM0 hMR one_pos le_rfl hscale hd1
  rw [S.dF_comm]
  show _ ≤ (wdist (S.toContSeq).D (S.ef z) (S.ef y)).toReal
  rw [one_mul] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 h1

open scoped Classical in
set_option maxHeartbeats 12800000 in
include hq in
/-- **The kernel of `h_□C'_□h_□` with the inputs in `ptsB(□)`.** -/
theorem hCh_kernel_pts [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {Kc θ : ℝ} (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmD S (CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f))) y ≤
      Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ *
        ∑ y' ∈ ptsB hM hR q, Real.exp (-(θ * dB S y y')) * nrmD S f y' := by
  set f' : Site (SequenceAverages.N0 S) → Mat := fun z => if hW S hM hR q z = 0 then 0 else f z with hf'd
  have hhf : CoreLean.WalkLocal.hq hM hR q f' = CoreLean.WalkLocal.hq hM hR q f := funext fun z => by
    show ((hW S hM hR q z : ℝ) : ℂ) • f' z = ((hW S hM hR q z : ℝ) : ℂ) • f z
    simp only [hf'd]
    split_ifs with h0
    · rw [h0]; simp
    · rfl
  have h := hCh_kernel hM hR hq hme heM hG U hKc hθ hloc f' y
  rw [hhf] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by
    have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    positivity))
  have hzero : ∀ y' ∈ (Finset.univ : Finset (Bp S)), y' ∉ ptsB hM hR q →
      Real.exp (-(θ * dB S y y')) * nrmD S f' y' = 0 := by
    intro y' _ hy'
    have h0 : hW S hM hR q y'.1 = 0 := by
      by_contra hW0
      exact hy' ((mem_ptsB hM hR).2 (Finset.mem_filter.2
        ⟨y'.2, y'.1, bc_of_detB S y'.2, y'.1, by rw [dinf_self'' S]; omega, hW0⟩))
    simp [nrmD, hf'd, h0]
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero]
  refine Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only [nrmD, hf'd]
  split_ifs
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

open scoped Classical in
/-- The points of `𝐁` beyond `2Ma_j` from the centre of `□`. -/
def farF : Finset (Bp S) := Finset.univ.filter fun y => 2 * sM S q.1 < dist (S.ef y.1) (cubeC hM hR (q := q))

open scoped Classical in
/-- The points of `𝐁` where `h_□` does not vanish. -/
def nearF : Finset (Bp S) := Finset.univ.filter fun y => hW S hM hR q y.1 ≠ 0

open scoped Classical in
include hq in
/-- **The block bound of `h_□C'_□h_□` from `ptsB(□)` to the support of `h_□`**, from a kernel bound of the local block
inverse. -/
theorem hCh_BB_near [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {Kc θ : ℝ} (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z)) :
    BB (aB S) (dB S)
      (fun f => CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f)))
      (nrmD S) (nrmD S) (nearF hM hR (q := q)) (ptsB hM hR q) (Real.sqrt N * Kc) (-4) θ := by
  intro f y
  refine ⟨fun hy => ?_, fun _ => ?_⟩
  · have h0 : hW S hM hR q y.1 = 0 := by
      by_contra h; exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    show ‖((hW S hM hR q y.1 : ℝ) : ℂ) •
      (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f)) y.1‖ = 0
    rw [h0]; simp
  · refine (hCh_kernel_pts hM hR hq hme heM hG U hKc hθ hloc f y).trans (le_of_eq ?_)
    rw [aB_zpow_neg_four]

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The far part of `R_C`**: `(1 - χ_□)Xh_□C'_□h_□` has the block bound
`(c L⁴b_X√N K_c e^{-(δ/8)M/L³}, 0, ½δ)` from `ptsB(□)` to the points beyond `2Ma_j`, `δ = min{ρ_X, θ}`. -/
theorem RC_far [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {bX ρX Kc θ c : ℝ} (hbX : 0 ≤ bX) (hρX : 0 ≤ ρX) (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hX : BB (aB S) (dB S) (XgD S hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bX (2 + 2) ρX)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hε : (4 : ℤ).natAbs * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * min ρX θ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * min ρX θ / 4 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      ((fun g => hmul (fun z => 1 - chiC hM hR (q := q) z) (XgD S hG U g)) ∘
        (fun f => CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f))))
      (nrmD S) (nrmD S) (farF hM hR (q := q)) (ptsB hM hR q)
      (c * (S.L : ℝ) ^ (-4 : ℤ).natAbs * (bX * (Real.sqrt N * Kc)) *
        Real.exp (-(1 / 2 * min ρX θ / 4 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))
      (2 + 2 + -4) ((1 - 1 / 2) * min ρX θ) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hδ0 : 0 ≤ min ρX θ := le_min hρX hθ
  -- the left factor `(1 - χ_□)X` on the points beyond `2Ma_j`
  have h1 : BB (aB S) (dB S) (fun g => hmul (fun z => 1 - chiC hM hR (q := q) z) (XgD S hG U g)) (nrmD S) (nrmD S)
      (farF hM hR (q := q)) Finset.univ bX (2 + 2) ρX := by
    intro f y
    have hchi : ∀ z, nrmD S (hmul (fun z => 1 - chiC hM hR (q := q) z) (XgD S hG U f)) z =
        |1 - chiC hM hR (q := q) z.1| * nrmD S (XgD S hG U f) z := fun z => by
      simp only [nrmD, hmul]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · have hc : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by
        by_contra h; exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
      rw [hchi]
      have : chiC hM hR (q := q) y.1 = 1 := by unfold chiC; rw [if_pos hc]
      rw [this, sub_self, abs_zero, zero_mul]
    · have hc : ¬ dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 :=
        not_le.2 (Finset.mem_filter.1 hy).2
      rw [hchi]
      have : chiC hM hR (q := q) y.1 = 0 := by unfold chiC; rw [if_neg hc]
      rw [this, sub_zero, abs_one, one_mul]
      exact (hX f y).2 (Finset.mem_univ _)
  -- the right factor `h_□C'_□h_□` on the support of `h_□`
  have h2 := hCh_BB_near hM hR hq hme heM hG U hKc hθ hloc
  -- the distance between the two sets of points
  have hfar : ∀ y ∈ farF hM hR (q := q), ∀ z ∈ nearF hM hR (q := q),
      (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ dB S y z := fun y hy z hz =>
    dF_far_near hM hR hq (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hz).2
  have h1' := BB_rate_mono (fun y z => dB_nonneg _ y z) hnD (fun y _ => by
    have := aB_pos S y; positivity) (min_le_left ρX θ) h1
  have h2' := BB_rate_mono (fun y z => dB_nonneg _ y z) hnD (fun y _ => by
    have := aB_pos S y; have := Real.sqrt_nonneg (N : ℝ); positivity) (min_le_right ρX θ) h2
  exact BB_comp_far (aB_pos S) (fun y z => dB_nonneg _ y z) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) hnD hnD hbX (by have := Real.sqrt_nonneg (N : ℝ); positivity) hδ0
    (by norm_num) (by norm_num) hε hsum hfar h1' h2'

end WalkLocal
end CoreLean

end
