/-
The data operators of the walk expansion of the block inverse on the fine model (BALABAN_CORE.tex, the proof of the
statements of `thm:walks` on the block inverse), as endomorphisms of the site functions: the corner `E = 1_𝐁π` (the data,
supported in `𝐁` with values in `𝔤^c`), the local `X'_□ = extB_□πX_□RpL_□` and `C'_□ = extB_□C_□RpL_□` carried to the
sites, and the hypothesis `χ_□X'_□C'_□h_□E = χ_□h_□E` of `first_remainder_block_E`: at the points within `2Ma_j` of the
centre the local blocks lie in `Ω_D^□`, where `X_□C_□ = 1` after the compression (`P_T_cinv`).

* `EB`, `XqD`, `CqD`, `detB_near_iff`, `BD_near`, `hX_cube`.
-/
module

public import CoreLean.WalkBlockOps

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **The corner of the data**: `E = 1_𝐁π`. -/
def EB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  extBL S ∘ₗ piFun hG (SequenceIndex.BPt S) ∘ₗ RpL S

/-- **The local `X_□` carried to the sites**: `extB_□πQ'_□G'^2_□Q'^*_□RpL_□`. -/
def XqD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  extBL (cubeT hM hR hq hme heM) ∘ₗ piFun hG (SequenceIndex.BPt (cubeT hM hR hq hme heM)) ∘ₗ
    Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM))
      (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U) ∘ₗ
    RpL (cubeT hM hR hq hme heM)

/-- **The local block inverse carried to the sites**: `extB_□C_□RpL_□`. -/
def CqX (Ωq : Set (Site (SequenceAverages.N0 S))) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  extBL (cubeT hM hR hq hme heM) ∘ₗ
    blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
      Ωq ∘ₗ
    RpL (cubeT hM hR hq hme heM)

/-- `CqX` for the cube of `□` as the Dirichlet set. -/
abbrev CqD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  CqX hM hR hq hme heM (cubeD (S := S) hM hR hq hme heM) hG U

include hq in
/-- **Near the cube the points of the two determining sets coincide.** -/
lemma detB_near_iff {y : Site (SequenceAverages.N0 S)} (hy : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    y ∈ detB (cubeT hM hR hq hme heM).toDomSeq ↔ y ∈ detB S.toDomSeq := by
  have hsc := sc_near_eq hM hR hq hme heM hy
  refine (mem_detB_iff_inLat (cubeT hM hR hq hme heM) y).trans (Iff.trans ?_ (mem_detB_iff_inLat S y).symm)
  show Blocks.InLat S.L ((cubeT hM hR hq hme heM).toDomSeq.sc y) y ↔ Blocks.InLat S.L (S.toDomSeq.sc y) y
  rw [hsc]

include hq in
/-- **A point within `2Ma_j` of the centre is a point of the local `𝐁_D`.** -/
lemma BD_near {y : Site (SequenceAverages.N0 S)} (hy : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1)
    (hyB : y ∈ detB (cubeT hM hR hq hme heM).toDomSeq) :
    y ∈ BD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) := by
  classical
  have hs := sM_pos (S := S) q.1
  have hsc := sc_near_eq hM hR hq hme heM (x := y) (by linarith)
  refine Finset.mem_filter.2 ⟨hyB, fun x hx => ?_⟩
  have hx' : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y := by
    have : x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc y) y := hx
    rw [hsc] at this
    exact this
  exact blk_near_cubeD hM hR hq hme heM hy hx'
include hq in
/-- **`χ_□X'_□C'_□h_□E = χ_□h_□E`**, given the invertibility of the compressed local block kernel at `𝐔`. -/
theorem hX_cube [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hKl : IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
      (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM))
        (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    chiq hM hR q * XqD hM hR hq hme heM hG U * CqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q * EB hG =
      chiq hM hR q * CoreLean.WalkLocal.hq hM hR q * EB hG := by
  classical
  set T := cubeT hM hR hq hme heM
  set M := Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM))
    (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U) (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)
    with hMd
  set P := piB T hG (cubeD (S := S) hM hR hq hme heM) with hPd
  refine LinearMap.ext fun f => funext fun y => ?_
  set g : Site (SequenceAverages.N0 S) → Mat := CoreLean.WalkLocal.hq hM hR q (EB hG f) with hgd
  set ν : SequenceIndex.BPt T → Mat := RpL T g with hνd
  have hcin := CompressedInverse.P_T_cinv (P := P) (T := M) (fun μ => piB_idem T hG _ μ) hKl ν
  show ((chiC hM hR (q := q) y : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U (CqD hM hR hq hme heM hG U g)) y =
    ((chiC hM hR (q := q) y : ℝ) : ℂ) • g y
  have hs := sM_pos (S := S) q.1
  by_cases hc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1
  · congr 1
    have hiff := detB_near_iff hM hR hq hme heM (y := y) (by linarith)
    -- the value of `E f` and of `g` at `y`
    have hEf : ∀ hyS : y ∈ detB S.toDomSeq, EB hG f y = piProj hG (f y) := fun hyS => by
      show extB S (piFun hG _ (RpL S f)) y = _
      refine (dif_pos hyS).trans ?_
      show piProj hG (f (ptOfBP S (toBP S y hyS))) = _
      rw [ptOfBP_toBP S y hyS]
    by_cases hyB : y ∈ detB T.toDomSeq
    · have hyS : y ∈ detB S.toDomSeq := hiff.1 hyB
      have hBD := BD_near hM hR hq hme heM hc hyB
      set b := toBP T y hyB with hbd
      have hpb : ptOfBP T b = y := ptOfBP_toBP T y hyB
      have hval : (XqD hM hR hq hme heM hG U (CqD hM hR hq hme heM hG U g)) y = piProj hG (M (cinv P M ν) b) := by
        show extB T (piFun hG _ (M (RpL T (extB T (cinv P M ν))))) y = _
        refine (dif_pos hyB).trans ?_
        exact congrArg (fun m => piProj hG (M m b)) (RpL_extBL T (cinv P M ν))
      have hBD' : ptOfBP T b ∈ BD T (cubeD (S := S) hM hR hq hme heM) := hpb ▸ hBD
      have hb2 : piProj hG (M (cinv P M ν) b) = piProj hG (ν b) := by
        have h0 := congrFun hcin b
        change (if ptOfBP T b ∈ BD T (cubeD (S := S) hM hR hq hme heM) then piProj hG (M (cinv P M ν) b) else 0) =
          (if ptOfBP T b ∈ BD T (cubeD (S := S) hM hR hq hme heM) then piProj hG (ν b) else 0) at h0
        rwa [if_pos hBD', if_pos hBD'] at h0
      rw [hval, hb2]
      have hνb : ν b = g y := by
        show g (ptOfBP T b) = g y
        rw [hpb]
      rw [hνb]
      show piProj hG (((hW S hM hR q y : ℝ) : ℂ) • EB hG f y) = ((hW S hM hR q y : ℝ) : ℂ) • EB hG f y
      rw [hEf hyS, proj_smul, piProj_idem]
    · have hyS : y ∉ detB S.toDomSeq := fun h => hyB (hiff.2 h)
      have hE0 : EB hG f y = 0 := by
        show extB S _ y = 0
        exact dif_neg hyS
      have hL : (XqD hM hR hq hme heM hG U (CqD hM hR hq hme heM hG U g)) y = 0 := by
        show extB T _ y = 0
        exact dif_neg hyB
      rw [hL]
      show (0 : Mat) = ((hW S hM hR q y : ℝ) : ℂ) • EB hG f y
      rw [hE0, smul_zero]
  · have h0 : chiC hM hR (q := q) y = 0 := by unfold chiC; rw [if_neg hc]
    rw [h0]; simp

/-- **`Y_□ = Q'G'^2_□Q'^*` carried to the sites**: the given averages with the local `G'`. -/
def YqD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  extBL S ∘ₗ piFun hG (SequenceIndex.BPt S) ∘ₗ
    Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM))
      (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U) ∘ₗ
    RpL S

/-- `extB (RpL G)` is `G` on `𝐁` and `0` elsewhere. -/
lemma extB_RpL (T : SeqDom) (G' : Site (SequenceAverages.N0 T) → Mat) (z : Site (SequenceAverages.N0 T)) :
    extB T (RpL T G') z = if z ∈ detB T.toDomSeq then G' z else 0 := by
  classical
  by_cases hz : z ∈ detB T.toDomSeq
  · refine (dif_pos hz).trans ?_
    rw [if_pos hz]
    show G' (ptOfBP T (toBP T z hz)) = G' z
    rw [ptOfBP_toBP T z hz]
  · refine (dif_neg hz).trans ?_
    rw [if_neg hz]
include hq in
/-- **`χ_□Y_□h_□ = χ_□X'_□h_□`**: near the cube the averages and their transposes on the functions `h_□F` coincide. -/
theorem hY_cube [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    chiq hM hR q * YqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q =
      chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q := by
  classical
  set T := cubeT hM hR hq hme heM
  set GT := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) with hGT
  refine LinearMap.ext fun F => funext fun y => ?_
  set w : Site (SequenceAverages.N0 S) → Mat := CoreLean.WalkLocal.hq hM hR q F with hwd
  show ((chiC hM hR (q := q) y : ℝ) : ℂ) • (YqD hM hR hq hme heM hG U w) y =
    ((chiC hM hR (q := q) y : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U w) y
  have hs := sM_pos (S := S) q.1
  by_cases hc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1
  · congr 1
    have hiff := detB_near_iff hM hR hq hme heM (y := y) (by linarith)
    -- the restrictions to the two determining sets of `h_□F`
    have hS1 : extB S (RpL S w) = hmul (hW S hM hR q) (extB S (RpL S F)) := funext fun z => by
      rw [extB_RpL S w z, show hmul (hW S hM hR q) (extB S (RpL S F)) z =
        ((hW S hM hR q z : ℝ) : ℂ) • extB S (RpL S F) z from rfl, extB_RpL S F z]
      split_ifs <;> simp [hwd, CoreLean.WalkLocal.hq, hmulL, hmul]
    have hT1 : extB T (RpL T w) = hmul (hW S hM hR q) (extB S (RpL S F)) := funext fun (z : Site (SequenceAverages.N0 S)) => by
      rw [show hmul (hW S hM hR q) (extB S (RpL S F)) z =
        ((hW S hM hR q z : ℝ) : ℂ) • extB S (RpL S F) z from rfl, extB_RpL S F z]
      refine (extB_RpL T w z).trans ?_
      by_cases h0 : hW S hM hR q z = 0
      · have hw0 : w z = 0 := by
          show ((hW S hM hR q z : ℝ) : ℂ) • F z = 0
          rw [h0]; simp
        rw [h0]; simp [hw0]
      · have hd := dist_lt_of_hW_ne hM hR (q := q) h0
        have hiz := detB_near_iff hM hR hq hme heM (y := z) (by linarith)
        by_cases hz : z ∈ detB S.toDomSeq
        · refine (if_pos (hiz.2 hz)).trans ?_
          rw [if_pos hz]; rfl
        · refine (if_neg (fun h => hz (hiz.1 h))).trans ?_
          rw [if_neg hz, smul_zero]
    have hQs : QpStar S (Wf S U) (extB S (RpL S w)) = QpStar T (Wf T U) (extB T (RpL T w)) := by
      rw [hT1, hS1]
      exact QpStar_h_local hM hR hq hme heM U _
    by_cases hyS : y ∈ detB S.toDomSeq
    · have hyT : y ∈ detB T.toDomSeq := hiff.2 hyS
      have hL : (YqD hM hR hq hme heM hG U w) y =
          piProj hG (avgW S.toDomSeq (Wf S U) y (GT (GT (QpStar S (Wf S U) (extB S (RpL S w)))))) := by
        show extB S _ y = _
        refine (dif_pos hyS).trans ?_
        show piProj hG (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
          (GT (GT (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S w)))) (toBP S y hyS)) = _
        refine congrArg (piProj hG) ((Qpseq_eq S U _ (toBP S y hyS)).trans ?_)
        rw [ptOfBP_toBP S y hyS]
        exact congrArg (fun v => avgW S.toDomSeq (Wf S U) y (GT (GT v))) (QpseqStar_eq S U (RpL S w))
      have hR' : (XqD hM hR hq hme heM hG U w) y =
          piProj hG (avgW T.toDomSeq (Wf T U) y (GT (GT (QpStar T (Wf T U) (extB T (RpL T w)))))) := by
        show extB T _ y = _
        refine (dif_pos hyT).trans ?_
        show piProj hG (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U
          (GT (GT (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U (RpL T w)))) (toBP T y hyT)) = _
        refine congrArg (piProj hG) ((Qpseq_eq T U _ (toBP T y hyT)).trans ?_)
        rw [ptOfBP_toBP T y hyT]
        exact congrArg (fun v => avgW T.toDomSeq (Wf T U) y (GT (GT v))) (QpseqStar_eq T U (RpL T w))
      rw [hL, hR', hQs]
      exact congrArg (piProj hG) (avgW_local_eq hM hR hq hme heM U hc _)
    · have hyT : y ∉ detB T.toDomSeq := fun h => hyS (hiff.1 h)
      have hL : (YqD hM hR hq hme heM hG U w) y = 0 := by
        show extB S _ y = 0
        exact dif_neg hyS
      have hR' : (XqD hM hR hq hme heM hG U w) y = 0 := by
        show extB T _ y = 0
        exact dif_neg hyT
      rw [hL, hR']
  · have h0 : chiC hM hR (q := q) y = 0 := by unfold chiC; rw [if_neg hc]
    rw [h0]; simp

end WalkLocal
end CoreLean

end
