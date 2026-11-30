/-
The block inverse at the walk configuration on the corner of the data (BALABAN_CORE.tex, the proof of the statements
of `thm:walks` on the block inverse, "The series": "`Σ_nR_Cⁿ` converges in the block norms, `I - R_C` is invertible
with this inverse, and by `eq:first-remainder-block` the operator `Q'G'^2Q'^*` has the right inverse `C_0Σ_nR_Cⁿ` …
`C_0` has the block bound `(48B_sf, -4, δ)`, … its sum has the block bound `(96B_sf, -4, δ/32)`"), on the fine model:
the data are the site functions with the corner `E = 1_𝐁π` (`EB_idem`, `EB_XgD`, `EB_C0`); `C_0 = Σ_□h_□C'_□h_□` has
the block bound `(48√NK_c, -4, θ)` (`C0_kernel`, each source point in at most `48` sets `ptsB(□)`); a block bound
`(b_R, 0, δ_R)` of `R_CE` with `b_Rc ≤ ½` gives `‖R_CE‖ ≤ ½` (`RE_norm_le`, the values of `R_CE = E - XC_0E` being
supported on `𝐁`); `corner_series` inverts `A' = XE + 1 - E`, `corner_inverse_spec` gives `X(EA'^{-1}E) = E`, and
`series_kernel` gives the kernel of `EA'^{-1}E = (C_0E)Σ_n(R_CE)ⁿE`.

* `EB_idem`, `EB_XgD`, `EB_hCh`, `EB_C0`, `norm_le_of_detB`;
* `C0_kernel`, `toCLM`, `Acorner`, `block_inverse_walk`.
-/
import CoreLean.WalkRCSum
import CoreLean.WalksSeriesKer
import CoreLean.WalkCornerSeries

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

/-- **`E² = E`.** -/
lemma EB_idem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (f : Site (SequenceAverages.N0 S) → Mat) :
    EB (S := S) hG (EB hG f) = EB hG f := by
  show extBL S (piFun hG _ (RpL S (extBL S (piFun hG _ (RpL S f))))) = extBL S (piFun hG _ (RpL S f))
  rw [RpL_extBL, piFun_idem]

/-- **`EX = X`**: the values of `X` are data. -/
lemma EB_XgD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → Mat) : EB hG (XgD S hG U g) = XgD S hG U g := by
  unfold XgD EB
  simp only [LinearMap.comp_apply]
  rw [RpL_extBL, piFun_idem]

set_option maxHeartbeats 1600000 in
include hq in
/-- **`E h_□C'_□h_□ = h_□C'_□h_□`**: the values of `h_□C'_□h_□` are data. -/
lemma EB_hCh [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (v : Site (SequenceAverages.N0 S) → Mat) :
    EB hG (CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q v))) =
      CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q v)) := by
  classical
  set u := CoreLean.WalkLocal.hq hM hR q v with hud
  set B := blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
    (cubeD (S := S) hM hR hq hme heM) with hBd
  funext z
  by_cases hzS : z ∈ detB S.toDomSeq
  · show extB S (piFun hG _ (RpL S _)) z = _
    refine (dif_pos hzS).trans ?_
    show piProj hG ((CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U u)) (ptOfBP S (toBP S z hzS))) = _
    rw [ptOfBP_toBP S z hzS]
    show piProj hG (((hW S hM hR q z : ℝ) : ℂ) • (CqD hM hR hq hme heM hG U u) z) =
      ((hW S hM hR q z : ℝ) : ℂ) • (CqD hM hR hq hme heM hG U u) z
    rw [proj_smul]
    congr 1
    by_cases hzT : z ∈ detB (cubeT hM hR hq hme heM).toDomSeq
    · rw [show (CqD hM hR hq hme heM hG U u) z = B (RpL (cubeT hM hR hq hme heM) u)
          (toBP (cubeT hM hR hq hme heM) z hzT) from dif_pos hzT]
      have hv : B (RpL (cubeT hM hR hq hme heM) u) = piB (cubeT hM hR hq hme heM) hG
          (cubeD (S := S) hM hR hq hme heM) (B (RpL (cubeT hM hR hq hme heM) u)) :=
        (CompressedInverse.P_cinv (fun μ => piB_idem (cubeT hM hR hq hme heM) hG _ μ) _).symm
      rw [hv]
      simp only [piB, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs
      · exact piProj_idem hG _
      · simpa using proj_smul hG 0 (0 : Mat)
    · rw [show (CqD hM hR hq hme heM hG U u) z = 0 from dif_neg hzT]
      simpa using proj_smul hG 0 (0 : Mat)
  · show extB S (piFun hG _ (RpL S _)) z = _
    rw [show extB S (piFun hG _ (RpL S (CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U u)))) z = 0 from
      dif_neg hzS]
    show (0 : Mat) = ((hW S hM hR q z : ℝ) : ℂ) • (CqD hM hR hq hme heM hG U u) z
    by_cases h0 : hW S hM hR q z = 0
    · rw [h0]; simp
    · have hd := dist_lt_of_hW_ne hM hR (q := q) h0
      have hs := sM_pos (S := S) q.1
      have hzT : z ∉ detB (cubeT hM hR hq hme heM).toDomSeq := fun h =>
        hzS ((detB_near_iff hM hR hq hme heM (y := z) (by linarith)).1 h)
      rw [show (CqD hM hR hq hme heM hG U u) z = 0 from dif_neg hzT, smul_zero]

open scoped Classical in
/-- **`EC_0E = C_0E`**. -/
lemma EB_C0 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    EB hG * WalkIdentities.G0 (fun q => CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U) * EB hG =
      WalkIdentities.G0 (fun q => CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U) * EB hG := by
  refine LinearMap.ext fun f => ?_
  unfold WalkIdentities.G0
  simp only [Module.End.mul_apply, LinearMap.sum_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : (WalkBridge.toDomains S hM hR).InD q
  · simp only [CqA, dif_pos hq]
    exact EB_hCh hM hR hq hme heM hG U _
  · simp [hq_zero hM hR hq]

/-- **The norm of a function supported on `𝐁`** is at most a bound of its values there. -/
lemma norm_le_of_detB (v : Site (SequenceAverages.N0 S) → Mat) (hv : ∀ z, z ∉ detB S.toDomSeq → v z = 0)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ y : Bp S, nrmD S v y ≤ C) : ‖v‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hC).2 fun z => ?_
  by_cases hz : z ∈ detB S.toDomSeq
  · exact h ⟨z, hz⟩
  · rw [hv z hz, norm_zero]; exact hC

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The kernel of `C_0 = Σ_□h_□C'_□h_□`**: `(48√NK_c, -4, θ)`, each source point in at most `48` sets
`ptsB(□)`. -/
theorem C0_kernel [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {Kc θ : ℝ} (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z)) :
    BB (aB S) (dB S) ((WalkIdentities.G0 (fun q => CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U) :
      Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))) (nrmD S) (nrmD S)
      Finset.univ Finset.univ ((48 : ℕ) * (Real.sqrt N * Kc)) (-4) θ := by
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hb0 : 0 ≤ Real.sqrt N * Kc := by positivity
  have hap : ∀ y, 0 < aB S y ^ (-4 : ℤ) := fun y => zpow_pos (aB_pos S y) _
  have hT : ∀ q, BB (aB S) (dB S)
      (fun f => (CoreLean.WalkLocal.hq hM hR q * CqA hM hR hme heM hG U q * CoreLean.WalkLocal.hq hM hR q :
        Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) f)
      (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q) (Real.sqrt N * Kc) (-4) θ := fun q => by
    intro f y
    refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · simp only [CqA, dif_pos hq]
      refine (hCh_kernel_pts hM hR hq hme heM hG U hKc hθ (hloc q hq) f y).trans (le_of_eq ?_)
      rw [aB_zpow_neg_four]
    · rw [hq_zero hM hR hq]
      show ‖((0 * CqA hM hR hme heM hG U q * 0 : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) f) y.1‖ ≤ _
      simp only [zero_mul, LinearMap.zero_apply, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg hb0 (hap y).le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hnD _ _))
  have hsum := BB_sum_count hnD (fun y => mul_nonneg hb0 (hap y).le)
    (fun f y => by unfold nrmD; rw [Finset.sum_apply]; exact norm_sum_le _ _) hT (card_ptsB_le hM hR hM3)
  intro f y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun hy => ?_⟩
  have h := (hsum f y).2 hy
  unfold WalkIdentities.G0
  rw [LinearMap.sum_apply]
  exact h

/-- Linear maps of the site functions as continuous linear maps. -/
abbrev toCLM (A : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) :
    (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) :=
  LinearMap.toContinuousLinearMap A

/-- **`A' = XE + 1 - E`** on the site functions. -/
def Acorner [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) :=
  toCLM (XgD S hG U) * toCLM (EB hG) + (1 - toCLM (EB hG))

open scoped Classical in
set_option maxHeartbeats 12800000 in
/-- **The block inverse at the walk configuration on the corner**: `A' = XE + 1 - E` is invertible,
`C = EA'^{-1}E` is a right inverse of `X` on the data (`XCμ = Eμ`), and `C` has the block bound
`(2·48√NK_c·√N·√N, -4, min{θ, δ_R}/2)`, given the local invertibility (`hKl`), the kernels of the local block inverses
(`hloc`), and a block bound `(b_R, 0, δ_R)` of `R_CE` with `b_Rc ≤ ½`. -/
theorem block_inverse_walk [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
        (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM))
          (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))))
    {Kc θ bR δR c : ℝ} (hKc : 0 ≤ Kc) (hθ : 0 < θ) (hbR : 0 ≤ bR) (hδR : 0 < δR)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hRE : BB (aB S) (dB S) (fun f => RCtot hM hR hme heM hG U (EB hG f)) (nrmD S) (nrmD S) Finset.univ
      Finset.univ bR (2 + 2 + -4) δR)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(min θ δR / 2 * dB S y z)) ≤ c) (hsmall : bR * c ≤ 1 / 2) :
    IsUnit (Acorner hG U) ∧
      (∀ μ, XgD S hG U (EB hG (Ring.inverse (Acorner hG U) (EB hG μ))) = EB hG μ) ∧
      ∀ μ y, nrmD S (EB hG (Ring.inverse (Acorner hG U) (EB hG μ))) y ≤
        2 * ((48 : ℕ) * (Real.sqrt N * Kc) * Real.sqrt N * aB S y ^ (-4 : ℤ)) *
          (Real.sqrt N * ∑ y', Real.exp (-(min θ δR / 2 * dB S y y')) * nrmD S μ y') := by
  set X' := toCLM (XgD S hG U) with hX'
  set E' := toCLM (EB (S := S) hG) with hE'
  set C' := toCLM (WalkIdentities.G0 (fun q => CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U)) with hC'
  set R' := toCLM (RCtot hM hR hme heM hG U) with hR'
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  set δW := min θ δR with hδW
  have hδW : 0 < δW := lt_min hθ hδR
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  -- the corner identities
  have hE : E' * E' = E' := ContinuousLinearMap.ext fun f => EB_idem hG f
  have hC : E' * C' * E' = C' * E' := ContinuousLinearMap.ext fun f => LinearMap.congr_fun (EB_C0 hM hR hme heM hG U) f
  have hId : X' * C' * E' = E' - R' * E' := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun (first_remainder_block_fine hM hR hme heM hG U (XgD S hG U) hKl) f
  have hXE : E' * X' = X' := ContinuousLinearMap.ext fun g => EB_XgD hG U g
  -- the kernel of `R_CE`
  have hz : ((2 : ℤ) + 2 + -4) = 0 := by norm_num
  have hRE' := BB_rate_mono hd hnD (fun y _ => by rw [hz, zpow_zero, mul_one]; exact hbR) (min_le_right θ δR) hRE
  have hRF : FBound (nrmD S) (dB S) δW ⇑(R' * E') Finset.univ fun _ => bR := fun μ y =>
    ⟨(hRE' μ y).1, fun hy => by have := (hRE' μ y).2 hy; rwa [hz, zpow_zero, mul_one] at this⟩
  -- `‖R_CE‖ ≤ b_Rc`
  have hsumδ : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δW * dB S y z)) ≤ c := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  have hRn : ‖R' * E'‖ ≤ bR * c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hbR hc) fun f => ?_
    have hval : (R' * E') f = E' f - X' (C' (E' f)) := by
      have := congrArg (fun T => T f) hId
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] at this ⊢
      rw [this]; abel
    refine norm_le_of_detB _ (fun z hz => ?_) (by positivity) fun y => ?_
    · rw [hval, Pi.sub_apply]
      have h1 : E' f z = 0 := dif_neg hz
      have h2 : X' (C' (E' f)) z = 0 := dif_neg hz
      rw [h1, h2, sub_zero]
    · refine ((hRF f y).2 (Finset.mem_univ _)).trans ?_
      have hfy : ∀ y', nrmD S f y' ≤ ‖f‖ := fun y' => norm_le_pi_norm f y'.1
      calc bR * ∑ z ∈ Finset.univ, Real.exp (-(δW * dB S y z)) * nrmD S f z
          ≤ bR * ∑ z : Bp S, Real.exp (-(δW * dB S y z)) * ‖f‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hfy z) (Real.exp_pos _).le) hbR
        _ = bR * (∑ z : Bp S, Real.exp (-(δW * dB S y z))) * ‖f‖ := by rw [← Finset.sum_mul]; ring
        _ ≤ bR * c * ‖f‖ := by gcongr; exact hsumδ y
  have hR1 : ‖R' * E'‖ < 1 := lt_of_le_of_lt hRn (by linarith)
  -- the inverse of `A'`
  obtain ⟨hA, hAinv⟩ := corner_series X' C' R' E' hE hC hId hR1
  have hAc : Acorner hG U = X' * E' + (1 - E') := rfl
  refine ⟨hAc ▸ hA, fun μ => ?_, fun μ y => ?_⟩
  · have h := corner_inverse_spec X' E' hE hXE hA
    have := congrArg (fun T => T μ) h
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [hAc]
    exact this
  -- the kernel of `C = EA'^{-1}E = (C_0E)Σ_n(R_CE)ⁿE`
  have hform : E' (Ring.inverse (X' * E' + (1 - E')) (E' μ)) = (C' * E' * ∑' n : ℕ, (R' * E') ^ n) (E' μ) := by
    rw [hAinv]
    have h0 : E' * (1 - E') = 0 := by rw [mul_sub, mul_one, hE, sub_self]
    have : E' * ((C' * E' + (1 - E')) * ∑' n : ℕ, (R' * E') ^ n) = C' * E' * ∑' n : ℕ, (R' * E') ^ n := by
      rw [← mul_assoc, mul_add, h0, add_zero, ← mul_assoc, hC]
    exact congrArg (fun T => T (E' μ)) this
  rw [hAc]
  show nrmD S (E' (Ring.inverse (X' * E' + (1 - E')) (E' μ))) y ≤ _
  rw [hform]
  -- the kernel of `C_0E`
  have hap : ∀ y, 0 < aB S y ^ (-4 : ℤ) := fun y => zpow_pos (aB_pos S y) _
  have hC0 := C0_kernel hM hR hme heM hG U hM3 hKc hθ.le hloc
  have hC0E := BB_diag_right (fun y => dF_self S y.1) hnD hnD (Real.sqrt_nonneg (N : ℝ)) hC0
    (fun f y => nrmD_EB_le hG f y) (fun y _ => by have := hap y; positivity)
  have hC0E' := BB_rate_mono hd hnD (fun y _ => by have := hap y; positivity) (min_le_left θ δR) hC0E
  have hFF : FBound (nrmD S) (dB S) δW ⇑(C' * E') Finset.univ
      fun y => (48 : ℕ) * (Real.sqrt N * Kc) * Real.sqrt N * aB S y ^ (-4 : ℤ) := fun μ y =>
    ⟨(hC0E' μ y).1, fun hy => (hC0E' μ y).2 hy⟩
  have hk := series_kernel (C' * E') (R' * E') hnD (fun v y => norm_le_pi_norm v y.1)
    (fun v w y => norm_add_le _ _) (fun v y => norm_neg _) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hδW
    (fun y => by have := hap y; positivity) hbR hFF hRF hR1 hsum hsmall (E' μ) y
  refine hk.trans (mul_le_mul_of_nonneg_left ?_ (by have := hap y; positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y' _ => ?_
  have := nrmD_EB_le hG μ y'
  calc Real.exp (-(δW / 2 * dB S y y')) * nrmD S (E' μ) y'
      ≤ Real.exp (-(δW / 2 * dB S y y')) * (Real.sqrt N * nrmD S μ y') :=
        mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    _ = _ := by ring

end WalkLocal
end CoreLean

end
