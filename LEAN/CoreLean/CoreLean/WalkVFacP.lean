/-
The projection term of the factor `V_□` (BALABAN_CORE.tex, the proof of `thm:walks` for `G`, the step "the factor
`V_□`": "if `y ∈ □`, the value at `x` of `(DPD^* - DP_□D^*)h_□v = D(P - P_□)g` … is bounded by
Lemma~\ref{lem:projection-difference}(iii) with `P_𝒟 = 𝒟P`, applied to the restrictions of `g` to the blocks"), on the
fine model: the block bound of `J ↦ 1_□𝒟(P - P_□)g`, `g = D^*(h_□G_□h_□J)`, is the composition (`BB_comp`) of the
block bound of `1_□𝒟(P - P_□)1_Y` (`proj_diff_iii`) with that of `J ↦ g` (`g_BB`), since `g` is supported in the
blocks of `Y` (`hmul_blkI_of_nrmB`).

* `hmul_blkI_of_nrmB`; `projV_BB` (the outputs in `□`), `projVout_BB` (the outputs outside `□`, `𝒟Pg`).
-/
import CoreLean.WalkVFacG3
import CoreLean.WalkProjIIIOut

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A function whose block norms vanish off `Y` is its own restriction to the blocks of `Y`.** -/
lemma hmul_blkI_of_nrmB (T : SeqDom) [NeZero N] {Y : Finset (Bp T)} {f : Site (SequenceAverages.N0 T) → Mat}
    (h : ∀ y, y ∉ Y → nrmB T f y = 0) : hmul (blkI T Y) f = f := by
  funext x
  set y : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
  have hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y.1) y.1 := mem_blk_bc T x
  show ((blkI T Y x : ℝ) : ℂ) • f x = f x
  rw [blkI_of_mem Y hx]
  split_ifs with hy
  · rw [Complex.ofReal_one, one_smul]
  · have h0 : ‖f x‖ ≤ 0 := (norm_le_nrmB f y hx).trans (le_of_eq (h y hy))
    rw [norm_le_zero_iff.1 h0, smul_zero]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
set_option maxHeartbeats 400000 in
include hq in
/-- **The projection term of `V_□`**: `J ↦ 1_□𝒟(P - P_□)D^*(h_□G_□h_□J)` has the block bound
`(cL(b_Pb_g), p_P + 1, (1 - α)δ)` from all blocks to `□`. -/
theorem projV_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (h : Site (SequenceAverages.N0 S) → ℝ) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    (Yin : Finset (Bp S)) {bP bg δ α c : ℝ} {pP : ℤ} (hbP : 0 ≤ bP) (hbg : 0 ≤ bg) (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hεp : (1 : ℤ).natAbs * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ α * δ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(α * δ / 2 * dB S y z)) ≤ c)
    (hP : BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q)))
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (hmul (blkI S Yin) f)) -
          Dl (PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
            (hmul (blkI S Yin) f))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin bP pP δ)
    (hg : BB (aB S) (dB S) (gOp hM hR hq hme heM hG U h) (nrmB1 S) (nrmB S) Yin Finset.univ bg 1 δ) :
    BB (aB S) (dB S)
      (fun J => hmul (blkI S (inF hM hR (q := q)))
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (gOp hM hR hq hme heM hG U h J)) -
          Dl (PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
            (gOp hM hR hq hme heM hG U h J))))
      (nrmB1 S) (nrmB S) (inF hM hR (q := q)) Finset.univ (c * (S.L : ℝ) ^ (1 : ℤ).natAbs * (bP * bg)) (pP + 1)
      ((1 - α) * δ) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hc := BB_comp (aB_pos S) (fun y z => dB_nonneg S y z) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) (fun J y => Finset.sum_nonneg fun μ _ => nrmB_nonneg (J μ) y)
    (fun v y => nrmB_nonneg v y) hbP hbg hδ hα0 hα1 hεp hsum hP hg
  refine BB_congr (fun J => ?_) hc
  exact congrArg (fun g => hmul (blkI S (inF hM hR (q := q)))
    (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ g) -
      Dl (PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) g)))
    (hmul_blkI_of_nrmB S fun y hy => (hg J y).1 hy)

open scoped Classical in
set_option maxHeartbeats 400000 in
include hq in
/-- **The projection term of `V_□` outside `□`**: `J ↦ 1_{𝐁∖□}𝒟PD^*(h_□G_□h_□J)` has the block bound
`(cL(b_Pb_g), p_P + 1, (1 - α)δ)` from all blocks to the points outside `□`. -/
theorem projVout_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (h : Site (SequenceAverages.N0 S) → ℝ) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    (Yin : Finset (Bp S)) {bP bg δ α c : ℝ} {pP : ℤ} (hbP : 0 ≤ bP) (hbg : 0 ≤ bg) (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hεp : (1 : ℤ).natAbs * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ α * δ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(α * δ / 2 * dB S y z)) ≤ c)
    (hP : BB (aB S) (dB S)
      (fun f => hmul (blkI S (outF hM hR (q := q)))
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (hmul (blkI S Yin) f))))
      (nrmB S) (nrmB S) (outF hM hR (q := q)) Yin bP pP δ)
    (hg : BB (aB S) (dB S) (gOp hM hR hq hme heM hG U h) (nrmB1 S) (nrmB S) Yin Finset.univ bg 1 δ) :
    BB (aB S) (dB S)
      (fun J => hmul (blkI S (outF hM hR (q := q)))
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (gOp hM hR hq hme heM hG U h J))))
      (nrmB1 S) (nrmB S) (outF hM hR (q := q)) Finset.univ (c * (S.L : ℝ) ^ (1 : ℤ).natAbs * (bP * bg)) (pP + 1)
      ((1 - α) * δ) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hc := BB_comp (aB_pos S) (fun y z => dB_nonneg S y z) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) (fun J y => Finset.sum_nonneg fun μ _ => nrmB_nonneg (J μ) y)
    (fun v y => nrmB_nonneg v y) hbP hbg hδ hα0 hα1 hεp hsum hP hg
  refine BB_congr (fun J => ?_) hc
  exact congrArg (fun g => hmul (blkI S (outF hM hR (q := q)))
    (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ g)))
    (hmul_blkI_of_nrmB S fun y hy => (hg J y).1 hy)

end WalkLocal
end CoreLean

end
