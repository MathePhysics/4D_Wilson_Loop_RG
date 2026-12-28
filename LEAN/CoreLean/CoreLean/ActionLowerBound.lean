module

public import CoreLean.ActionLowerRem
public import CoreLean.ActionQuadratic

@[expose] public section

/-! # The lower bound of the polarisation of the action, attained

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(i), the lower bound: "we differentiate
`M^j(e^{ia₀Y(tB)}) = e^{itB}` at `t = 0` … By `eq:action-polarisation-field`, `Π^a(B, B) = ⟨∂X₀, ∂X₀⟩`".

The form `Y(B) = a₀^{−1}i^{−1}Log C(B)` is holomorphic at `0` with `Y(0) = 0` (`zoneY_zero`, `zoneY_hasFDerivAt`);
let `w = Y'(0)B`, so that `Y(tB) = tw + o(t)` (`zoneY_curve`). In the axial gauge of `id` the relative averages of
`a₀Y(tB)` are exactly `tB` (`zone_remMap`), so `a_jQ_jw = B` (`zoneY_constraint`); `Φ(tB) = A(e^{ia₀Y(tB)})`
(`actPhi_eq_Y`) gives `Π^a(B, B) = ⟨∂w, ∂w⟩` (`zoneY_energy`); and for `B` with values in `𝔤` the forms `Y(tB)`, `t`
real, take values in `𝔤`, hence so does `w` (`zoneY_real`). The core takes the real part of `Y'(0)B - ∂ω̃`; in the
axial gauge the gauge term is absent and `Y'(0)B` itself is real.
* `eq_zero_of_smul_isLittleO`, `eq_zero_of_sq_isLittleO`, `zoneY_zero`, `zoneY_hasFDerivAt`, `zoneY_curve`,
  `zoneY_constraint`, `zoneY_energy`, `zoneY_real`, `action_lower_attained`. -/

open Set Filter Topology Metric Asymptotics
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal ActionAxial

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- If `tv = o(t)` for real `t → 0`, then `v = 0`. -/
lemma eq_zero_of_smul_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : E}
    (h : (fun t : ℝ => (t : ℂ) • v) =o[𝓝 0] (fun t => t)) : v = 0 := by
  by_contra hv
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖((t : ℝ) : ℂ) • v‖ ≤ ‖v‖ / 2 * ‖t‖ ∧ t ≠ 0 :=
    ((h.def (half_pos hpos)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, h3, ht⟩ := hev.exists
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at h3
  have := abs_pos.2 ht
  nlinarith only [h3, this, hpos]

omit [NeZero N] in
/-- If `t²z = o(t²)` for real `t → 0`, then `z = 0`. -/
lemma eq_zero_of_sq_isLittleO {z : ℂ} (h : (fun t : ℝ => (t : ℂ) ^ 2 * z) =o[𝓝 0] (fun t => t ^ 2)) : z = 0 := by
  by_contra hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖((t : ℝ) : ℂ) ^ 2 * z‖ ≤ ‖z‖ / 2 * ‖t ^ 2‖ ∧ t ≠ 0 :=
    ((h.def (half_pos hpos)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, h3, ht⟩ := hev.exists
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at h3
  have := pow_pos (abs_pos.2 ht) 2
  nlinarith only [h3, this, hpos]

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

lemma zoneY_apply (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))) :
    zoneY S Q hj c B μ x = (aC (zoneT S Q univ j hj))⁻¹ • ((1 / Complex.I) • LogM ((zoneC S Q hj c B μ x : Matˣ) : Mat)) :=
  rfl

lemma zoneY_zero (c : ZoneChart S Q univ j hj) : zoneY S Q hj c 0 = 0 := by
  funext μ x
  rw [zoneY_apply, zoneC_zero]
  simp [oneC, LogM]

/-- **`Y` is holomorphic at `0`.** -/
lemma zoneY_hasFDerivAt (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q) :
    HasFDerivAt (zoneY S Q hj c) (fderiv ℂ (zoneY S Q hj c) 0) 0 := by
  have h : ∀ μ x, AnalyticAt ℂ (fun B => zoneY S Q hj c B μ x) 0 := fun μ x => by
    have hC := zoneC_analyticAt S Q hj c hr μ x
    have hL : AnalyticAt ℂ (LogM (N := N)) (((zoneC S Q hj c 0 μ x : Matˣ) : Mat)) :=
      analyticOnNhd_LogM _ (by rw [zoneC_zero]; simp [oneC])
    have hLC := AnalyticAt.comp (g := LogM (N := N)) (f := fun B => ((zoneC S Q hj c B μ x : Matˣ) : Mat)) hL hC
    exact (hLC.fun_const_smul (c := (1 / Complex.I))).fun_const_smul (c := (aC (zoneT S Q univ j hj))⁻¹)
  exact (differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun x => (h μ x).differentiableAt).hasFDerivAt

/-- **`Y(tB) = tw + o(t)`** with `w = Y'(0)B`. -/
lemma zoneY_curve (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (B : LBond (zoneT S Q univ j hj) → Mat) :
    (fun t : ℝ => zoneY S Q hj c ((t : ℂ) • B) - (t : ℂ) • fderiv ℂ (zoneY S Q hj c) 0 B) =o[𝓝 0] (fun t => t) := by
  have hK := zoneY_hasFDerivAt S Q hj c hr
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hK
  simp only [zero_add, zoneY_zero, sub_zero] at hK
  have hT : Tendsto (fun t : ℝ => (t : ℂ) • B) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)
  have hO : (fun t : ℝ => (t : ℂ) • B) =O[𝓝 0] (fun t => t) := by
    refine IsBigO.of_bound ‖B‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_real, mul_comm]
  have h := (hK.comp_tendsto hT).trans_isBigO hO
  refine h.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
  simp only [Function.comp_apply, map_smul]

/-- **`a_jQ_jw = B`.** -/
lemma zoneY_constraint (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (cb : LBond (zoneT S Q univ j hj)) :
    RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb
      (fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B)) = (B cb : Mat) := by
  have hcurve := zoneY_curve S Q hj c hr (dataL hG _ B)
  have hT : Tendsto (fun t : ℝ => (t : ℂ) • dataL hG _ B) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)
  have hrem := hT.eventually (zone_remMap S Q hj c hr hj1)
  have hwO : (fun t : ℝ => (t : ℂ) • fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B)) =O[𝓝 0] (fun t => t) := by
    refine IsBigO.of_bound ‖fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B)‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_real, mul_comm]
  have hYO : (fun t : ℝ => zoneY S Q hj c ((t : ℂ) • dataL hG _ B)) =O[𝓝 0] (fun t => t) := by
    have := hcurve.isBigO.add hwO
    simpa only [sub_add_cancel] using this
  have hC := ((Cseq_isLittleO_oneC (zoneT S Q univ j hj) cb).comp_tendsto
    (hYO.trans_tendsto (continuous_id.tendsto' 0 0 rfl))).trans_isBigO hYO
  have hL := ((RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb).isBigO_comp
    _ (𝓝 (0 : ℝ))).trans_isLittleO hcurve
  rw [← sub_eq_zero]
  refine eq_zero_of_smul_isLittleO ((hL.neg_left.sub hC).congr' ?_ EventuallyEq.rfl)
  filter_upwards [hrem] with t ht
  have hlie : ∀ cb', ((t : ℂ) • dataL hG _ B) cb' ∈ G.lieC := fun cb' =>
    (G.lieCSubmodule hG).smul_mem (t : ℂ) (B cb').2
  have h1 := ht hlie cb
  have h2 : ((t : ℂ) • dataL hG _ B) cb = (t : ℂ) • (B cb : Mat) := rfl
  rw [h2] at h1
  have h3 : RemainderLink.Cseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb
      (zoneY S Q hj c ((t : ℂ) • dataL hG _ B)) = (t : ℂ) • (B cb : Mat) -
        RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb
          (zoneY S Q hj c ((t : ℂ) • dataL hG _ B)) := by
    rw [← h1]; rfl
  simp only [Function.comp_apply, h3, map_sub, map_smul, smul_sub]
  abel

/-- **`Π^a(B, B) = ⟨∂w, ∂w⟩`.** -/
lemma zoneY_energy (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    actForm S Q hj c B B = curvEnergy (aC (zoneT S Q univ j hj)) (fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B)) := by
  have hcurve := zoneY_curve S Q hj c hr (dataL hG _ B)
  have hwO : (fun t : ℝ => (t : ℂ) • fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B)) =O[𝓝 0] (fun t => t) := by
    refine IsBigO.of_bound ‖fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B)‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_real, mul_comm]
  have hYO : (fun t : ℝ => zoneY S Q hj c ((t : ℂ) • dataL hG _ B)) =O[𝓝 0] (fun t => t) := by
    have := hcurve.isBigO.add hwO
    simpa only [sub_add_cancel] using this
  have hY0 : Tendsto (fun t : ℝ => zoneY S Q hj c ((t : ℂ) • dataL hG _ B)) (𝓝 0) (𝓝 0) :=
    hYO.trans_tendsto (continuous_id.tendsto' 0 0 rfl)
  have hB0 : Tendsto (fun t : ℝ => (t : ℂ) • B) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)
  have hBO : (fun t : ℝ => (t : ℂ) • B) =O[𝓝 0] (fun t => t) := by
    refine IsBigO.of_bound ‖B‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_real, mul_comm]
  have hcube : ∀ {f : ℝ → ℝ}, f =O[𝓝 0] (fun t => t) → (fun t => f t ^ 3) =o[𝓝 0] (fun t => t ^ 2) := fun hf =>
    (hf.pow 3).trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3))
  -- `Φ(tB) = ½Π^a(tB, tB) + O(t³)`
  obtain ⟨C, hT⟩ := actPhi_taylor S Q hj c hr
  have hP1 : (fun t : ℝ => actPhi S Q hj c ((t : ℂ) • B) - 1 / 2 * actForm S Q hj c ((t : ℂ) • B) ((t : ℂ) • B))
      =o[𝓝 0] (fun t => t ^ 2) :=
    (IsBigO.of_bound C ((hB0.eventually hT).mono fun t ht => by rw [norm_pow, norm_norm]; exact ht)).trans_isLittleO
      (hcube hBO.norm_left)
  -- `A(e^{ia₀Y}) = ½⟨∂Y, ∂Y⟩ + O(|Y|³)`
  have hP2 : (fun t : ℝ => action (expMul (aC (zoneT S Q univ j hj)) (zoneY S Q hj c ((t : ℂ) • dataL hG _ B)) oneC) -
      1 / 2 * curvEnergy (aC (zoneT S Q univ j hj)) (zoneY S Q hj c ((t : ℂ) • dataL hG _ B))) =o[𝓝 0]
      (fun t => t ^ 2) := by
    refine (IsBigO.of_bound ((Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
      ((4 * ‖aC (zoneT S Q univ j hj)‖) ^ 3 * Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖)))
      ?_).trans_isLittleO (hcube hYO.norm_left)
    filter_upwards [hY0.eventually (Metric.closedBall_mem_nhds (0 : Form1 N (SequenceAverages.N0
      (zoneT S Q univ j hj))) one_pos)] with t ht
    rw [dist_zero_right] at ht
    refine (action_one_expansion (aC (zoneT S Q univ j hj)) (aC_ne _) _).trans ?_
    rw [norm_pow, norm_norm]
    have hy0 : 0 ≤ ‖zoneY S Q hj c ((t : ℂ) • dataL hG _ B)‖ := norm_nonneg _
    have ha0 : 0 ≤ ‖aC (zoneT S Q univ j hj)‖ := norm_nonneg _
    have e2 : Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖ * ‖zoneY S Q hj c ((t : ℂ) • dataL hG _ B)‖) ≤
        Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖) :=
      Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * ‖aC (zoneT S Q univ j hj)‖)
        linarith only [this])
    have hk : (0 : ℝ) ≤ (Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) := by positivity
    calc _ ≤ (Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
          ((4 * ‖aC (zoneT S Q univ j hj)‖ * ‖zoneY S Q hj c ((t : ℂ) • dataL hG _ B)‖) ^ 3 *
            Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) hk
      _ = _ := by ring
  -- `⟨∂Y, ∂Y⟩ = t²⟨∂w, ∂w⟩ + o(t²)`
  have q1 : ∀ (z : ℂ) (u : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))),
      curvEnergy (aC (zoneT S Q univ j hj)) (z • u) = z ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) u :=
    fun z u => curvEnergy_smul _ z u
  have q2 : ∀ u v : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)),
      ‖curvEnergy (aC (zoneT S Q univ j hj)) u - curvEnergy (aC (zoneT S Q univ j hj)) v‖ ≤
        (Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
          (16 * ‖aC (zoneT S Q univ j hj)‖ ^ 2) * ‖u - v‖ * (‖u‖ + ‖v‖) :=
    fun u v => curvEnergy_sub_le _ (aC_ne _) u v
  have hP3 := quad_along (curvEnergy (aC (zoneT S Q univ j hj))) (by positivity) q1 q2 hcurve
  -- `Φ(tB) = A(e^{ia₀Y(tB)})`
  have hP0 : (fun t : ℝ => actPhi S Q hj c ((t : ℂ) • B) -
      action (expMul (aC (zoneT S Q univ j hj)) (zoneY S Q hj c ((t : ℂ) • dataL hG _ B)) oneC)) =o[𝓝 0]
      (fun t => t ^ 2) := by
    have hT' : Tendsto (fun t : ℝ => (t : ℂ) • dataL hG _ B) (𝓝 0) (𝓝 0) :=
      (Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hT'.eventually (zoneC_near S Q hj c hr)] with t ht
    have e : dataL hG _ ((t : ℂ) • B) = (t : ℂ) • dataL hG _ B := map_smul _ _ _
    rw [actPhi_eq_Y S Q hj c _ (by rw [e]; exact ht.1), e, sub_self]
  rw [← sub_eq_zero]
  refine eq_zero_of_sq_isLittleO ((((hP0.sub hP1).add hP2).add (hP3.const_mul_left (1 / 2 : ℂ))).const_mul_left
    (2 : ℂ) |>.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl)
  simp only [actForm_smul]
  ring

/-- **For `B` with values in `𝔤`, `w` takes values in `𝔤`.** -/
lemma zoneY_real (hGc : IsClosed G.mats) (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (hB : ∀ cb, (B cb : Mat) ∈ G.lie)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))) :
    fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B) μ x ∈ G.lie := by
  obtain ⟨r, hr0, -, hlog⟩ := log_mem_lie G hGc
  have hT : Tendsto (fun t : ℝ => (t : ℂ) • dataL hG _ B) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)
  -- `C(tB)` is near `id`
  have hCc := (zoneC_analyticAt S Q hj c hr μ x).continuousAt.tendsto
  rw [zoneC_zero] at hCc
  have hnear := hT.eventually (hCc.eventually (Metric.closedBall_mem_nhds _ hr0))
  have hsmall := hT.eventually (Metric.ball_mem_nhds (0 : LBond (zoneT S Q univ j hj) → Mat) hr)
  -- `Y(tB)` takes values in `𝔤`
  have hYreal : ∀ᶠ t : ℝ in 𝓝 0, zoneY S Q hj c ((t : ℂ) • dataL hG _ B) μ x ∈ G.lie := by
    filter_upwards [hnear, hsmall] with t hn hs
    rw [dist_zero_right] at hs
    have hBl : ∀ cb, ((t : ℂ) • dataL hG _ B) cb ∈ G.lie := fun cb => G.smul_mem_lie (hB cb) t
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll _ hs (fun cb => G.lie_subset_lieC (hBl cb))
    obtain ⟨-, -, -, hm⟩ := hreal hBl
    have hG' : zoneC S Q hj c ((t : ℂ) • dataL hG _ B) μ x ∈ G.carrier :=
      hm.2.1.1 ⟨(μ, x), ⟨mem_univ _, mem_univ _⟩⟩
    rw [dist_eq_norm] at hn
    have hl := (hlog _ hG' r (by simpa [oneC] using hn) le_rfl).1
    rw [zoneY_apply, show (aC (zoneT S Q univ j hj))⁻¹ = (((a0 (zoneT S Q univ j hj))⁻¹ : ℝ) : ℂ) by
      push_cast; rfl]
    exact G.smul_mem_lie hl _
  -- `w` is the limit of `t⁻¹Y(tB)`
  have hlim : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • zoneY S Q hj c ((t : ℂ) • dataL hG _ B) μ x) (𝓝[≠] 0)
      (𝓝 (fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B) μ x)) := by
    have h := (zoneY_curve S Q hj c hr (dataL hG _ B)).tendsto_inv_smul_nhds_zero
    have hp : Continuous fun Z : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)) => Z μ x :=
      (continuous_apply x).comp (continuous_apply μ)
    have h2 := ((hp.tendsto 0).comp h).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [Pi.zero_apply] at h2
    have h3 := h2.add_const (fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B) μ x)
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    have key : (t⁻¹ : ℝ) • (zoneY S Q hj c ((t : ℂ) • dataL hG _ B) - (t : ℂ) • fderiv ℂ (zoneY S Q hj c) 0
        (dataL hG _ B)) = ((t⁻¹ : ℝ) : ℂ) • zoneY S Q hj c ((t : ℂ) • dataL hG _ B) -
          fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B) := by
      rw [smul_sub, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ ht',
        one_smul]
    show ((t⁻¹ : ℝ) • (zoneY S Q hj c ((t : ℂ) • dataL hG _ B) - (t : ℂ) • fderiv ℂ (zoneY S Q hj c) 0
        (dataL hG _ B))) μ x + fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B) μ x = _
    rw [key, Pi.sub_apply, Pi.sub_apply, sub_add_cancel]
    rfl
  have hmem : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t⁻¹ : ℝ) : ℂ) • zoneY S Q hj c ((t : ℂ) • dataL hG _ B) μ x ∈
      (G.lieSubmodule hG : Set Mat) :=
    (hYreal.filter_mono nhdsWithin_le_nhds).mono fun t ht => G.smul_mem_lie ht _
  exact ((G.lieSubmodule hG).isClosed_of_finiteDimensional).mem_of_tendsto hlim hmem

/-- **The lower bound, attained**: for `B` with values in `𝔤` there is a `1`-form `w` with values in `𝔤`, `a_jQ_jw = B`
and `Π^a(B, B) = ⟨∂w, ∂w⟩`. -/
theorem action_lower_attained (hGc : IsClosed G.mats) (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (hj1 : 1 ≤ j) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (hB : ∀ cb, (B cb : Mat) ∈ G.lie) :
    ∃ X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)), (∀ μ x, X μ x ∈ G.lie) ∧
      (∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb X =
        (B cb : Mat)) ∧
      actForm S Q hj c B B = curvEnergy (aC (zoneT S Q univ j hj)) X :=
  ⟨_, zoneY_real S Q hj hGc c hr B hB, zoneY_constraint S Q hj c hr hj1 B, zoneY_energy S Q hj c hr B⟩

end RetainedSmallField
end CoreLean

end
