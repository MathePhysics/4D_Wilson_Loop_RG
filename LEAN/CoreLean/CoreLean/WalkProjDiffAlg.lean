/-
The identity of the difference of the block inverses of the given and of a local sequence (BALABAN_CORE.tex, the proof of
`lem:projection-difference`(ii)): with `ξ = C_□ν`, `χ₁` the indicator of `𝐁 ∩ □̃¹`, and `ρ = X(χ₁ξ) - ν`, one has
`χ₁ξ = Cν + Cρ`, and `ρ = ρ₁ + ρ₂ + ρ₃` with `ρ₁ = -χ₁X_□(1 - χ₁)ξ`, `ρ₂ = χ₁Q'(G'^2 - G'^2_□)Q'^*χ₁ξ`,
`ρ₃ = (1 - χ₁)Xχ₁ξ`; hence `((C - C_□)ν)(y) = -(Cρ)(y)` at the points of `□̃¹`. On the fine model the indicator
`χ₁` is `chiC` (the sites within `2Ma_j` of the centre), the data are the site functions with `Eν = ν`, and
`C = EA'^{-1}E`.

* `QpStar_psi_local`: `Q'^*(ψμ) = Q'^*_□(ψμ)` for a multiplier `ψ` supported within `2Ma_j` of the centre;
* `hY_psi`: `χ₁Y_□ψ = χ₁X_□ψ`; `hX_psi`: `χ₁X_□C_□ψE = χ₁ψE`; `EB_psiCq`: `E(ψC_□v) = ψC_□v`;
* `CB`, `CB_X`: `C(Xw) = w` for the data `w`; `rho1`, `rho2`, `rho3`; `rho_sum`; `CB_sub_Cq`.
-/
import CoreLean.WalkBlockInv

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- A multiplier supported within `2Ma_j` of the centre of the cube. -/
def NearSupp (ψ : Site (SequenceAverages.N0 S) → ℝ) : Prop :=
  ∀ z, ψ z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1

lemma chiC_near : NearSupp hM hR (q := q) (chiC hM hR (q := q)) := fun z hz => by
  unfold chiC at hz
  by_contra h
  exact hz (if_neg h)

include hq in
/-- **`Q'^*(ψμ) = Q'^*_□(ψμ)`** for a multiplier `ψ` supported within `2Ma_j` of the centre. -/
lemma QpStar_psi_local (U : Config N (SequenceAverages.N0 S)) {ψ : Site (SequenceAverages.N0 S) → ℝ}
    (hψ : NearSupp hM hR (q := q) ψ) (μ : Site (SequenceAverages.N0 S) → Mat) :
    QpStar S (Wf S U) (hmul ψ μ) =
      QpStar (cubeT hM hR hq hme heM) (Wf (cubeT hM hR hq hme heM) U) (hmul ψ μ) := by
  classical
  funext x
  have hs := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hm1 : 1 ≤ S.mM := by
    by_contra h0; push_neg at h0
    have : S.mM = 0 := by omega
    rw [this, pow_zero] at hM; omega
  -- the side of a block of a scale at most `j + 1` is at most `Ma_j`
  have hside : ∀ i : ℕ, i ≤ (q.1 : ℕ) + 1 → (S.L : ℝ) ^ i * eta S.L S.k ≤ sM S q.1 := fun i hi => by
    have h1 : (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hi
    have h2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (by positivity)
    have e : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      simp only [sM, sp]; push_cast; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (h1.trans h2) heta.le
  by_cases hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1
  · have hsc := sc_near_eq hM hR hq hme heM hx
    have hbc : bc (cubeT hM hR hq hme heM).toDomSeq x = bc S.toDomSeq x := by unfold bc; rw [hsc]; rfl
    have hscb : (cubeT hM hR hq hme heM).toDomSeq.sc (bc S.toDomSeq x) = S.toDomSeq.sc (bc S.toDomSeq x) := by
      have h1 := sc_bc (cubeT hM hR hq hme heM).toDomSeq x
      have h2 := sc_bc S.toDomSeq x
      rw [hbc] at h1
      exact h1.trans (hsc.trans h2.symm)
    have hW := Wf_local_eq (cubeLoc hM hR hme heM (r := 0) hq) U hscb x
    unfold QpStar
    rw [hbc]
    change Ad (Wf S U (bc S.toDomSeq x) x)⁻¹ _ = Ad (Wf (cubeT hM hR hq hme heM) U (bc S.toDomSeq x) x)⁻¹ _
    rw [hW]
    exact rfl
  · -- far from the cube both sides vanish
    push_neg at hx
    have hS0 : ψ (bc S.toDomSeq x) = 0 := by
      by_contra h0
      have hd := hψ _ h0
      have hsc1 : (S.toDomSeq).sc (bc S.toDomSeq x) ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
      have hdx := dist_blk_le (S := S) (mem_blk_bc S x)
      have hsd := hside _ hsc1
      have := dist_triangle (S.ef x) (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q))
      linarith
    have hT0 : ψ (bc (cubeT hM hR hq hme heM).toDomSeq x) = 0 := by
      by_contra h0
      have hd := hψ _ h0
      have hsc1 := sc_cube_le_succ hM hR hq hme heM (bc (cubeT hM hR hq hme heM).toDomSeq x)
      have hdx := dist_blk_le (S := cubeT hM hR hq hme heM) (mem_blk_bc (cubeT hM hR hq hme heM) x)
      have hsd := hside _ hsc1
      have hL : ((cubeT hM hR hq hme heM).L : ℝ) = S.L := rfl
      have hk : eta (cubeT hM hR hq hme heM).L (cubeT hM hR hq hme heM).k = eta S.L S.k := rfl
      have hef : (cubeT hM hR hq hme heM).ef (bc (cubeT hM hR hq hme heM).toDomSeq x) =
          S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x) := rfl
      have hefx : (cubeT hM hR hq hme heM).ef x = S.ef x := rfl
      rw [hL, hk, hef, hefx] at hdx
      have h5 : dist (S.ef x) (S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x)) ≤ sM S q.1 := hdx.trans hsd
      have h6 : dist (S.ef x) (cubeC hM hR (q := q)) ≤ dist (S.ef x) (S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x)) +
          dist (S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x)) (cubeC hM hR (q := q)) := dist_triangle _ _ _
      linarith
    unfold QpStar hmul
    rw [hS0]
    change Ad _ (((0 : ℝ) : ℂ) • μ (bc S.toDomSeq x)) =
      Ad _ (((ψ (bc (cubeT hM hR hq hme heM).toDomSeq x) : ℝ) : ℂ) • μ (bc (cubeT hM hR hq hme heM).toDomSeq x))
    rw [hT0]
    simp [Ad]

set_option maxHeartbeats 1600000 in
include hq in
/-- **`χ₁Y_□ψ = χ₁X_□ψ`** for a multiplier `ψ` supported within `2Ma_j` of the centre. -/
theorem hY_psi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {ψ : Site (SequenceAverages.N0 S) → ℝ} (hψ : NearSupp hM hR (q := q) ψ) :
    chiq hM hR q * YqD hM hR hq hme heM hG U * hmulL ψ = chiq hM hR q * XqD hM hR hq hme heM hG U * hmulL ψ := by
  classical
  set T := cubeT hM hR hq hme heM
  set GT := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) with hGT
  refine LinearMap.ext fun F => funext fun y => ?_
  set w : Site (SequenceAverages.N0 S) → Mat := hmulL ψ F with hwd
  show ((chiC hM hR (q := q) y : ℝ) : ℂ) • (YqD hM hR hq hme heM hG U w) y =
    ((chiC hM hR (q := q) y : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U w) y
  have hs := sM_pos (S := S) q.1
  by_cases hc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1
  · congr 1
    have hiff := detB_near_iff hM hR hq hme heM (y := y) (by linarith)
    -- the restrictions to the two determining sets of `ψF`
    have hS1 : extB S (RpL S w) = hmul ψ (extB S (RpL S F)) := funext fun z => by
      rw [extB_RpL S w z, show hmul ψ (extB S (RpL S F)) z = ((ψ z : ℝ) : ℂ) • extB S (RpL S F) z from rfl,
        extB_RpL S F z]
      split_ifs <;> simp [hwd, hmulL, hmul]
    have hT1 : extB T (RpL T w) = hmul ψ (extB S (RpL S F)) := funext fun (z : Site (SequenceAverages.N0 S)) => by
      rw [show hmul ψ (extB S (RpL S F)) z = ((ψ z : ℝ) : ℂ) • extB S (RpL S F) z from rfl, extB_RpL S F z]
      refine (extB_RpL T w z).trans ?_
      by_cases h0 : ψ z = 0
      · have hw0 : w z = 0 := by
          show ((ψ z : ℝ) : ℂ) • F z = 0
          rw [h0]; simp
        rw [h0]; simp [hw0]
      · have hd := hψ z h0
        have hiz := detB_near_iff hM hR hq hme heM (y := z) (by linarith)
        by_cases hz : z ∈ detB S.toDomSeq
        · refine (if_pos (hiz.2 hz)).trans ?_
          rw [if_pos hz]; rfl
        · refine (if_neg (fun h => hz (hiz.1 h))).trans ?_
          rw [if_neg hz, smul_zero]
    have hQs : QpStar S (Wf S U) (extB S (RpL S w)) = QpStar T (Wf T U) (extB T (RpL T w)) := by
      rw [hT1, hS1]
      exact QpStar_psi_local hM hR hq hme heM U hψ _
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

set_option maxHeartbeats 1600000 in
include hq in
/-- **`χ₁X_□C_□ψE = χ₁ψE`**, given the invertibility of the compressed local block kernel at `𝐔`. -/
theorem hX_psi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hKl : IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
      (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM))
        (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))))
    (ψ : Site (SequenceAverages.N0 S) → ℝ) :
    chiq hM hR q * XqD hM hR hq hme heM hG U * CqD hM hR hq hme heM hG U * hmulL ψ * EB hG =
      chiq hM hR q * hmulL ψ * EB hG := by
  classical
  set T := cubeT hM hR hq hme heM
  set M := Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM))
    (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U) (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)
    with hMd
  set P := piB T hG (cubeD (S := S) hM hR hq hme heM) with hPd
  refine LinearMap.ext fun f => funext fun y => ?_
  set g : Site (SequenceAverages.N0 S) → Mat := hmulL ψ (EB hG f) with hgd
  set ν : SequenceIndex.BPt T → Mat := RpL T g with hνd
  have hcin := CompressedInverse.P_T_cinv (P := P) (T := M) (fun μ => piB_idem T hG _ μ) hKl ν
  show ((chiC hM hR (q := q) y : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U (CqD hM hR hq hme heM hG U g)) y =
    ((chiC hM hR (q := q) y : ℝ) : ℂ) • g y
  have hs := sM_pos (S := S) q.1
  by_cases hc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1
  · congr 1
    have hiff := detB_near_iff hM hR hq hme heM (y := y) (by linarith)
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
      show piProj hG (((ψ y : ℝ) : ℂ) • EB hG f y) = ((ψ y : ℝ) : ℂ) • EB hG f y
      rw [hEf hyS, proj_smul, piProj_idem]
    · have hyS : y ∉ detB S.toDomSeq := fun h => hyB (hiff.2 h)
      have hE0 : EB hG f y = 0 := by
        show extB S _ y = 0
        exact dif_neg hyS
      have hL : (XqD hM hR hq hme heM hG U (CqD hM hR hq hme heM hG U g)) y = 0 := by
        show extB T _ y = 0
        exact dif_neg hyB
      rw [hL]
      show (0 : Mat) = ((ψ y : ℝ) : ℂ) • EB hG f y
      rw [hE0, smul_zero]
  · have h0 : chiC hM hR (q := q) y = 0 := by unfold chiC; rw [if_neg hc]
    rw [h0]; simp

set_option maxHeartbeats 1600000 in
include hq in
/-- **`E(ψC_□v) = ψC_□v`** for a multiplier `ψ` supported within `2Ma_j` of the centre: these values are data. -/
lemma EB_psiCq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {ψ : Site (SequenceAverages.N0 S) → ℝ} (hψ : NearSupp hM hR (q := q) ψ) (v : Site (SequenceAverages.N0 S) → Mat) :
    EB hG (hmulL ψ (CqD hM hR hq hme heM hG U v)) = hmulL ψ (CqD hM hR hq hme heM hG U v) := by
  classical
  set B := blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
    (cubeD (S := S) hM hR hq hme heM) with hBd
  funext z
  by_cases hzS : z ∈ detB S.toDomSeq
  · show extB S (piFun hG _ (RpL S _)) z = _
    refine (dif_pos hzS).trans ?_
    show piProj hG ((hmulL ψ (CqD hM hR hq hme heM hG U v)) (ptOfBP S (toBP S z hzS))) = _
    rw [ptOfBP_toBP S z hzS]
    show piProj hG (((ψ z : ℝ) : ℂ) • (CqD hM hR hq hme heM hG U v) z) =
      ((ψ z : ℝ) : ℂ) • (CqD hM hR hq hme heM hG U v) z
    rw [proj_smul]
    congr 1
    by_cases hzT : z ∈ detB (cubeT hM hR hq hme heM).toDomSeq
    · rw [show (CqD hM hR hq hme heM hG U v) z = B (RpL (cubeT hM hR hq hme heM) v)
          (toBP (cubeT hM hR hq hme heM) z hzT) from dif_pos hzT]
      have hv : B (RpL (cubeT hM hR hq hme heM) v) = piB (cubeT hM hR hq hme heM) hG
          (cubeD (S := S) hM hR hq hme heM) (B (RpL (cubeT hM hR hq hme heM) v)) :=
        (CompressedInverse.P_cinv (fun μ => piB_idem (cubeT hM hR hq hme heM) hG _ μ) _).symm
      rw [hv]
      simp only [piB, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs
      · exact piProj_idem hG _
      · simpa using proj_smul hG 0 (0 : Mat)
    · rw [show (CqD hM hR hq hme heM hG U v) z = 0 from dif_neg hzT]
      simpa using proj_smul hG 0 (0 : Mat)
  · show extB S (piFun hG _ (RpL S _)) z = _
    rw [show extB S (piFun hG _ (RpL S (hmulL ψ (CqD hM hR hq hme heM hG U v)))) z = 0 from dif_neg hzS]
    show (0 : Mat) = ((ψ z : ℝ) : ℂ) • (CqD hM hR hq hme heM hG U v) z
    by_cases h0 : ψ z = 0
    · rw [h0]; simp
    · have hd := hψ z h0
      have hs := sM_pos (S := S) q.1
      have hzT : z ∉ detB (cubeT hM hR hq hme heM).toDomSeq := fun h =>
        hzS ((detB_near_iff hM hR hq hme heM (y := z) (by linarith)).1 h)
      rw [show (CqD hM hR hq hme heM hG U v) z = 0 from dif_neg hzT, smul_zero]

/-- **The block inverse `C = EA'^{-1}E`** on the site functions. -/
def CB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (μ : Site (SequenceAverages.N0 S) → Mat) : Site (SequenceAverages.N0 S) → Mat :=
  EB hG (Ring.inverse (Acorner (S := S) hG U) (EB hG μ))

lemma CB_sub [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (μ μ' : Site (SequenceAverages.N0 S) → Mat) : CB hG U (μ - μ') = CB hG U μ - CB hG U μ' := by
  unfold CB; rw [map_sub, map_sub, map_sub]

lemma CB_add [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (μ μ' : Site (SequenceAverages.N0 S) → Mat) : CB hG U (μ + μ') = CB hG U μ + CB hG U μ' := by
  unfold CB; rw [map_add, map_add, map_add]

/-- **`C(Xw) = w` for the data `w`**: `A'w = Xw` when `Ew = w`, and `A'^{-1}A' = 1`. -/
lemma CB_X [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U)) {w : Site (SequenceAverages.N0 S) → Mat} (hw : EB hG w = w) :
    CB hG U (XgD S hG U w) = w := by
  have hAw : Acorner (S := S) hG U w = XgD S hG U w := by
    show XgD S hG U (EB hG w) + (w - EB hG w) = XgD S hG U w
    rw [hw, sub_self, add_zero]
  have hinv : Ring.inverse (Acorner (S := S) hG U) (Acorner (S := S) hG U w) = w := by
    rw [← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel _ hA, ContinuousLinearMap.one_apply]
  unfold CB
  rw [EB_XgD, ← hAw, hinv, hw]

/-- `ρ₁ = -χ₁X_□(1 - χ₁)C_□ν`. -/
def rho1 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (ν : Site (SequenceAverages.N0 S) → Mat) : Site (SequenceAverages.N0 S) → Mat :=
  -chiq hM hR q (XqD hM hR hq hme heM hG U (hmulL (fun z => 1 - chiC hM hR (q := q) z)
    (CqD hM hR hq hme heM hG U ν)))

/-- `ρ₂ = χ₁(X - Y_□)χ₁C_□ν`. -/
def rho2 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (ν : Site (SequenceAverages.N0 S) → Mat) : Site (SequenceAverages.N0 S) → Mat :=
  chiq hM hR q (XgD S hG U (chiq hM hR q (CqD hM hR hq hme heM hG U ν)) -
    YqD hM hR hq hme heM hG U (chiq hM hR q (CqD hM hR hq hme heM hG U ν)))

/-- `ρ₃ = (1 - χ₁)Xχ₁C_□ν`. -/
def rho3 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (ν : Site (SequenceAverages.N0 S) → Mat) : Site (SequenceAverages.N0 S) → Mat :=
  hmulL (fun z => 1 - chiC hM hR (q := q) z) (XgD S hG U (chiq hM hR q (CqD hM hR hq hme heM hG U ν)))

lemma hmul_split (ψ : Site (SequenceAverages.N0 S) → ℝ) (v : Site (SequenceAverages.N0 S) → Mat) :
    hmulL ψ v + hmulL (fun z => 1 - ψ z) v = v := by
  funext z
  show ((ψ z : ℝ) : ℂ) • v z + ((1 - ψ z : ℝ) : ℂ) • v z = v z
  rw [← add_smul]; push_cast; rw [add_sub_cancel, one_smul]

include hq in
/-- **`X(χ₁C_□ν) - ν = ρ₁ + ρ₂ + ρ₃`** for the data `ν` with `χ₁ν = ν`. -/
theorem rho_sum [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hKl : IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
      (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM))
        (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))))
    {ν : Site (SequenceAverages.N0 S) → Mat} (hνE : EB hG ν = ν) (hνχ : chiq hM hR q ν = ν) :
    XgD S hG U (chiq hM hR q (CqD hM hR hq hme heM hG U ν)) - ν =
      rho1 hM hR hq hme heM hG U ν + rho2 hM hR hq hme heM hG U ν + rho3 hM hR hq hme heM hG U ν := by
  set ξ := CqD hM hR hq hme heM hG U ν with hξ
  set χ := chiq hM hR q with hχd
  set X := XgD S hG U with hXd
  set Xq := XqD hM hR hq hme heM hG U with hXqd
  set Y := YqD hM hR hq hme heM hG U with hYd
  -- `χ₁Y_□χ₁ξ = χ₁X_□χ₁ξ`
  have hY : χ (Y (χ ξ)) = χ (Xq (χ ξ)) :=
    LinearMap.congr_fun (hY_psi hM hR hq hme heM hG U (chiC_near hM hR (q := q))) ξ
  -- `χ₁X_□ξ = χ₁ν = ν`
  have hX : χ (Xq ξ) = ν := by
    have h := LinearMap.congr_fun (hX_psi hM hR hq hme heM hG U hKl (chiC hM hR (q := q))) ν
    have e1 : (chiq hM hR q * XqD hM hR hq hme heM hG U * CqD hM hR hq hme heM hG U *
        hmulL (chiC hM hR (q := q)) * EB hG : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν = χ (Xq ξ) := by
      show χ (Xq (CqD hM hR hq hme heM hG U (chiq hM hR q (EB hG ν)))) = _
      rw [hνE, hνχ]
    have e2 : (chiq hM hR q * hmulL (chiC hM hR (q := q)) * EB hG :
        Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν = ν := by
      show chiq hM hR q (chiq hM hR q (EB hG ν)) = ν
      rw [hνE, hνχ, hνχ]
    rw [← e1, h, e2]
  -- `ξ = χ₁ξ + (1 - χ₁)ξ`, and `Xw = χ₁Xw + (1 - χ₁)Xw`
  have hsξ := hmul_split (chiC hM hR (q := q)) ξ
  have hsX := hmul_split (chiC hM hR (q := q)) (X (χ ξ))
  have hXq : Xq (χ ξ) = Xq ξ - Xq (hmulL (fun z => 1 - chiC hM hR (q := q) z) ξ) := by
    rw [eq_sub_iff_add_eq, ← map_add]
    exact congrArg Xq hsξ
  unfold rho1 rho2 rho3
  rw [← hξ, ← hχd, ← hXd, ← hXqd, ← hYd, map_sub χ, hY, hXq, map_sub χ, hX]
  calc X (χ ξ) - ν = (χ (X (χ ξ)) + hmulL (fun z => 1 - chiC hM hR (q := q) z) (X (χ ξ))) - ν := by
        rw [show χ (X (χ ξ)) = hmulL (chiC hM hR (q := q)) (X (χ ξ)) from rfl, hsX]
    _ = _ := by abel

include hq in
/-- **`((C - C_□)ν)(y) = -(Cρ)(y)`** at the points of `□̃¹`, for the data `ν` with `χ₁ν = ν`. -/
theorem CB_sub_Cq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U))
    (hKl : IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
      (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM))
        (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))))
    {ν : Site (SequenceAverages.N0 S) → Mat} (hνE : EB hG ν = ν) (hνχ : chiq hM hR q ν = ν)
    {y : Site (SequenceAverages.N0 S)} (hy : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) :
    CB hG U ν y - CqD hM hR hq hme heM hG U ν y =
      -(CB hG U (rho1 hM hR hq hme heM hG U ν) + CB hG U (rho2 hM hR hq hme heM hG U ν) +
        CB hG U (rho3 hM hR hq hme heM hG U ν)) y := by
  set ξ := CqD hM hR hq hme heM hG U ν with hξ
  have hw : EB hG (chiq hM hR q ξ) = chiq hM hR q ξ := EB_psiCq hM hR hq hme heM hG U (chiC_near hM hR (q := q)) ν
  have hρ := rho_sum hM hR hq hme heM hG U hKl hνE hνχ
  have hC : CB hG U (XgD S hG U (chiq hM hR q ξ) - ν) = chiq hM hR q ξ - CB hG U ν := by
    rw [CB_sub, CB_X hG U hA hw]
  rw [hρ, CB_add, CB_add] at hC
  rw [hC]
  have hχy : (chiq hM hR q ξ) y = ξ y := by
    show ((chiC hM hR (q := q) y : ℝ) : ℂ) • ξ y = ξ y
    rw [show chiC hM hR (q := q) y = 1 from if_pos hy]; simp
  simp only [Pi.sub_apply, hχy]
  abel

end WalkLocal
end CoreLean

end
