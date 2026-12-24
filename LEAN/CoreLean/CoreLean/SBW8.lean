module

public import CoreLean.WalkBlockDirichletMiddle

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bound of `h_□C_□h_□` from the kernel at the one cube

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "`𝓘_□` has the block bound
`(B_sf, -4, δ)` in `□`". `blockDirichlet_windowed_inv_entry` and `blockDirichlet_windowed_inv_bound`
(WalkClippedBlockKernel, WalkBlockDirichletMiddle) give this bound from the kernel bound of the local block inverses of
all the cubes, of which their proofs use the one of `□` only; at a quadruple admissible on `□̃⁹` only the local block
inverse of `□` has the kernel bound (`clipped_cube_block_kernel`). `windowed_entry_core`, `windowed_entry_one`,
`windowed_bound_one` are the same statements with the kernel bound at `□` only, with the same proofs.
* `windowed_entry_core`, `windowed_entry_one`, `windowed_bound_one`. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ (Fine → Mat)

open scoped Classical in
/-- The entry of `h_□C_□h_□` between two points of `𝐁` where both cutoffs are nonzero. -/
theorem windowed_entry_core (U : Config N (SequenceAverages.N0 S))
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hlocq : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (y y' : Bp S) (Z : Mat) (hy : hWDir S hM hR hD q y.1 ≠ 0) (hy' : hWDir S hM hR hD q y'.1 ≠ 0) :
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    ‖(hWDir S hM hR hD q y.1 : ℂ) • L (Pi.single y'.1 ((hWDir S hM hR hD q y'.1 : ℂ) • Z)) y.1‖ ≤
      Real.sqrt N * K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
        Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖ := by
  classical
  intro L
  have hmem (x : Fine) : hWDir S hM hR hD q x ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let C := blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let W := (hWDir S hM hR hD q y'.1 : ℂ) • Z
  have hsize := sM_pos (S := S) q.1
  have hd := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hy)
  have hd' := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hy')
  have hnear : dist (S.ef y.1) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by linarith
  have hnear' : dist (S.ef y'.1) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by linarith
  have hyt : (y.1 : Site (SequenceAverages.N0 T)) ∈ detB T.toDomSeq :=
    (detB_near_iff hM hR hqt hme heM hnear).2 y.2
  have hyt' : (y'.1 : Site (SequenceAverages.N0 T)) ∈ detB T.toDomSeq :=
    (detB_near_iff hM hR hqt hme heM hnear').2 y'.2
  let b := toBP T y.1 hyt
  let b' := toBP T y'.1 hyt'
  have hb : ptOfBP T b = y.1 := ptOfBP_toBP T y.1 hyt
  have hb' : ptOfBP T b' = y'.1 := ptOfBP_toBP T y'.1 hyt'
  have hsingle : RpL T (Pi.single y'.1 W) = Pi.single b' W := restrict_single_det T y'.1 hyt' W
  have hEval : L (Pi.single y'.1 W) y.1 = C (Pi.single b' W) b := by
    have hL : L = blockSiteInverse hG T D U := by
      dsimp only [L, blockDirichletLocalInv]
      exact dite_eq_left hq
    rw [hL]
    change extB T (C (RpL T (Pi.single y'.1 W))) y.1 = _
    rw [hsingle]
    exact dite_eq_left hyt
  have hW : hs W ≤ ‖Z‖ := by
    refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
    dsimp only [W]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmem y'.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hmem y'.1).2
  have key := hlocq b b' W
  have hsc := sc_near_eq hM hR hqt hme heM hnear
  have hdist : S.dF y.1 y'.1 ≤ T.dF (ptOfBP T b) (ptOfBP T b') := by
    rw [hb, hb']
    exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) _ _
  have hE : Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) ≤ Real.exp (-(θ * S.dF y.1 y'.1)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hdist hθ))
  have hpow : T.toDomSeq.sc (ptOfBP T b) = S.toDomSeq.sc y.1 := by
    rw [hb]
    exact hsc
  change hs (C (Pi.single b' W) b) ≤ _ at key
  rw [hpow] at key
  change ‖(hWDir S hM hR hD q y.1 : ℂ) • L (Pi.single y'.1 W) y.1‖ ≤ _
  rw [hEval, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmem y.1).1]
  calc
    _ ≤ ‖C (Pi.single b' W) b‖ := mul_le_of_le_one_left (norm_nonneg _) (hmem y.1).2
    _ ≤ Real.sqrt N * hs (C (Pi.single b' W) b) := CoreLean.opNorm_le_sqrt_mul_hs _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg _)).trans ?_
      calc
        _ ≤ Real.sqrt N * (K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
              (Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖)) := by
          gcongr
          exact hs_nonneg _
        _ = _ := by ring

open scoped Classical in
/-- **The entry of `h_□C_□h_□`** with the kernel bound at `□` only (`blockDirichlet_windowed_inv_entry`). -/
theorem windowed_entry_one (U : Config N (SequenceAverages.N0 S))
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ) (q : (WalkBridge.toScales S hM hR).Idx)
    (hlocq : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (y y' : Bp S) (Z : Mat) :
    let H : Op := hCDir S hM hR hD q
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    ‖(H * L * H) (Pi.single y'.1 Z) y.1‖ ≤
      Real.sqrt N * K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
        Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖ := by
  classical
  intro H L
  let φ : Fine → Mat := Pi.single y'.1 Z
  let B := Real.sqrt N * K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
    Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hφ : H φ = Pi.single y'.1 ((hWDir S hM hR hD q y'.1 : ℂ) • Z) := by
    funext x
    change (hWDir S hM hR hD q x : ℂ) • (Pi.single y'.1 Z : Fine → Mat) x = _
    by_cases hx : x = y'.1
    · subst x; simp
    · simp [Pi.single_eq_of_ne hx]
  by_cases hy' : hWDir S hM hR hD q y'.1 = 0
  · have hz : H φ = 0 := by rw [hφ]; simp [hy', Pi.single_zero]
    change ‖(H * L) (H φ) y.1‖ ≤ B
    rw [hz, map_zero, Pi.zero_apply, norm_zero]
    exact hB
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra hq
    exact hy' (by simp [hWDir, Domains.hpu, hq])
  by_cases hy : hWDir S hM hR hD q y.1 = 0
  · change ‖(hWDir S hM hR hD q y.1 : ℂ) • L (H φ) y.1‖ ≤ _
    simpa [hy] using hB
  · change ‖(hWDir S hM hR hD q y.1 : ℂ) • L (H φ) y.1‖ ≤ B
    rw [hφ]
    exact windowed_entry_core hM hR hme heM hD hG U hK hθ q hq (hlocq hq) y y' Z hy hy'

open scoped Classical in
/-- **The block bound of `h_□C_□h_□`** on the cutoff points of `□`, with the kernel bound at `□` only
(`blockDirichlet_windowed_inv_bound`). -/
theorem windowed_bound_one (U : Config N (SequenceAverages.N0 S))
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hlocq : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z)) :
    let H : Module.End ℂ Form := hCDir S hM hR hD q
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    let I := blockDirichletCutoffData hM hR hD q
    BB (aB S) (dB S) (H * L * H : Module.End ℂ Form) (nrmD S) (nrmD S) I I
      (Real.sqrt N * K) (-4) θ := by
  classical
  dsimp only
  let H : Module.End ℂ Form := hCDir S hM hR hD q
  let D := S.ef ⁻¹' ΩD
  let E := blockSiteCorner hG S D
  let L := blockDirichletLocalInv hM hR hme heM hD hG U q
  let I := blockDirichletCutoffData hM hR hD q
  let A := H * L * H
  have ⟨hread, hkeep⟩ : A * E = A ∧ E * A = A :=
    blockDirichlet_windowed_inv_fixed hM hR hme heM hD hG U q hq
  have hbound := block_data_BBon_of_single hG D A hread I
    (B := Real.sqrt N * K) (θ := θ) (p := -4) (fun y z _ W => by
      have hv := windowed_entry_one hM hR hme heM hD hG U hK hθ q hlocq y z W
      have he : aB S y ^ (-4 : ℤ) = (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ := by
        rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        unfold aB
        rw [← pow_mul']
      rw [he]
      exact hv.trans (le_of_eq (by unfold dB; ring)))
  change BB (aB S) (dB S) A (nrmD S) (nrmD S) I I (Real.sqrt N * K) (-4) θ
  intro f y
  refine ⟨fun hy => ?_, fun _ => ?_⟩
  · have hm : ¬ (y.1 ∈ BD S D ∧ hWDir S hM hR hD q y.1 ≠ 0) :=
      fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
    change ‖A f y.1‖ = 0
    by_cases hD' : y.1 ∈ BD S D
    · have hW : hWDir S hM hR hD q y.1 = 0 := by by_contra h; exact hm ⟨hD', h⟩
      change ‖(hWDir S hM hR hD q y.1 : ℂ) • L (H f) y.1‖ = 0
      simp [hW]
    · have h := congrFun (LinearMap.congr_fun hkeep f) y.1
      change blockSiteCorner hG S D (A f) y.1 = A f y.1 at h
      rw [blockSiteCorner_apply, ite_eq_right hD'] at h
      rw [← h, norm_zero]
  · let g : Form := fun x => if x ∈ BD S D ∧ hWDir S hM hR hD q x ≠ 0 then f x else 0
    have hg (z : Bp S) (hz : z ∉ I) : nrmD S g z = 0 := by
      have he : ¬ (z.1 ∈ BD S D ∧ hWDir S hM hR hD q z.1 ≠ 0) :=
        fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
      simp [nrmD, g, he]
    have hf (z : Bp S) (hz : z ∈ I) : nrmD S g z = nrmD S f z := by
      have he : z.1 ∈ BD S D ∧ hWDir S hM hR hD q z.1 ≠ 0 := (Finset.mem_filter.mp hz).2
      simp [nrmD, g, he]
    have hmask : H (E g) = H (E f) := by
      funext x
      change (hWDir S hM hR hD q x : ℂ) • blockSiteCorner hG S D g x =
        (hWDir S hM hR hD q x : ℂ) • blockSiteCorner hG S D f x
      rw [blockSiteCorner_apply, blockSiteCorner_apply]
      by_cases hx : x ∈ BD S D
      · by_cases hW : hWDir S hM hR hD q x = 0 <;> simp [g, hx, hW]
      · simp [hx]
    have hAg : A g = A f := by
      calc
        _ = (A * E) g := congrArg (fun M : Module.End ℂ Form => M g) hread.symm
        _ = (A * E) f := congrArg (fun v : Form => H (L v)) hmask
        _ = _ := congrArg (fun M : Module.End ℂ Form => M f) hread
    have hh := (hbound g hg y).2 (Finset.mem_univ y)
    have hsum : (∑ z ∈ I, Real.exp (-(θ * dB S y z)) * nrmD S g z) =
        ∑ z ∈ I, Real.exp (-(θ * dB S y z)) * nrmD S f z :=
      Finset.sum_congr rfl fun z hz => congrArg _ (hf z hz)
    rw [hAg, hsum] at hh
    exact hh

end WalkLocal
end CoreLean
