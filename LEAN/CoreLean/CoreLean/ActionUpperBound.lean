module

public import CoreLean.ActionLowerRem
public import CoreLean.ActionUpper
public import CoreLean.ActionQuadratic

@[expose] public section

/-! # The upper bound of the polarisation of the action

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(i): "Dividing by `t²` and letting `t → 0` …
we obtain `Π^a(B, B) ⩽ ⟨∂X, ∂X⟩`."

Let `X` take values in `𝔤` with `a_jQ_jX = B`. The data `B_t = B^{(j)}(tX) = tB + 𝖢(tX)` of the comparison
configuration satisfy `B_t = tB + o(t)` (`Cseq_isLittleO_oneC`), so `Φ(B_t) = ½t²Π^a(B, B) + o(t²)`
(`actPhi_taylor`, `quad_along`), while `A(e^{ia₀tX}) = ½t²⟨∂X, ∂X⟩ + O(t³)` (`action_one_expansion`). The minimality
`Φ(B_t) ⩽ A(e^{ia₀tX})` (`comp_minimal`) gives `Re Π^a(B, B) ⩽ Re⟨∂X, ∂X⟩` (`action_upper_bound`).
* `coeff_le_of_littleO`, `action_upper_bound`. -/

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
/-- If `ct² ⩽ g(t) = o(t²)` near `0`, then `c ⩽ 0`. -/
lemma coeff_le_of_littleO {g : ℝ → ℝ} {c : ℝ} (hle : ∀ᶠ t in 𝓝 0, c * t ^ 2 ≤ g t)
    (hg : g =o[𝓝 0] (fun t => t ^ 2)) : c ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  have h2 := hg.def (half_pos hc)
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (c * t ^ 2 ≤ g t ∧ ‖g t‖ ≤ c / 2 * ‖t ^ 2‖) ∧ t ≠ 0 :=
    ((hle.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ⟨h1, h3⟩, ht⟩ := hev.exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at h3
  have hpos : 0 < t ^ 2 := by positivity
  have := (le_abs_self (g t)).trans h3
  nlinarith only [h1, this, hpos, hc]

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **`Re Π^a(B, B) ⩽ Re⟨∂X, ∂X⟩`** (see the module documentation). -/
theorem action_upper_bound (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (c : ZoneChart S Q univ j hj)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
    (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) (hX : ∀ μ x, X μ x ∈ G.lie)
    (hXB : ∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb X =
      (B cb : Mat)) :
    (actForm S Q hj c B B).re ≤ (curvEnergy (aC (zoneT S Q univ j hj)) X).re := by
  -- the data `B_t`, projected to `𝔤^c`
  let βL : ℝ → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG := fun t cb =>
    ⟨piProj hG (compData S Q hj X t cb), proj_mem hG _⟩
  -- `B_t - tB = 𝖢(tX)`
  have hdiff : ∀ t cb, ((βL t - (t : ℂ) • B) cb : Mat) = piL hG (RemainderLink.Cseq (zoneT S Q univ j hj)
      (fun _ => True) (fun W => LogM (W : Mat)) oneC cb ((t : ℂ) • X)) := fun t cb => by
    have hB : piL hG (B cb : Mat) = (B cb : Mat) :=
      piProj_self hG ((GaugeGroup.mem_lieCSubmodule _).mp (B cb).2)
    have hC : compData S Q hj X t cb - (t : ℂ) • (B cb : Mat) = RemainderLink.Cseq (zoneT S Q univ j hj)
        (fun _ => True) (fun W => LogM (W : Mat)) oneC cb ((t : ℂ) • X) := by
      rw [← hXB, ← map_smul]; rfl
    show piL hG (compData S Q hj X t cb) - (t : ℂ) • (B cb : Mat) = piL hG _
    rw [← hC, map_sub, map_smul, hB]
  have hlin : (fun t : ℝ => βL t - (t : ℂ) • B) =o[𝓝 0] (fun t => t) := by
    rw [isLittleO_pi]
    intro cb
    have hC := (Cseq_isLittleO_oneC (zoneT S Q univ j hj) cb).comp_tendsto
      ((Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp) : Tendsto (fun t : ℝ => (t : ℂ) • X) (𝓝 0) (𝓝 0))
    have hX' : (fun t : ℝ => (t : ℂ) • X) =O[𝓝 0] (fun t => t) := by
      refine IsBigO.of_bound ‖X‖ (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_real, mul_comm]
    rw [← isLittleO_norm_left]
    have h1 : (fun t : ℝ => ‖(βL t - (t : ℂ) • B) cb‖) = fun t : ℝ => ‖piL hG (RemainderLink.Cseq (zoneT S Q univ j hj)
        (fun _ => True) (fun W => LogM (W : Mat)) oneC cb ((t : ℂ) • X))‖ := funext fun t => by
      rw [← hdiff]; rfl
    rw [h1, isLittleO_norm_left]
    exact ((piL hG).isBigO_comp _ _).trans_isLittleO (hC.trans_isBigO hX')
  -- `Φ(B_t) = ½t²Π^a(B, B) + o(t²)`
  obtain ⟨C, hT⟩ := actPhi_taylor S Q hj c hr
  have hβO : (fun t : ℝ => βL t) =O[𝓝 0] (fun t => t) := by
    have h2 : (fun t : ℝ => (t : ℂ) • B) =O[𝓝 0] (fun t => t) := by
      refine IsBigO.of_bound ‖B‖ (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_real, mul_comm]
    simpa using hlin.isBigO.add h2
  have hβ0 : Tendsto βL (𝓝 0) (𝓝 0) := hβO.trans_tendsto (continuous_id.tendsto' 0 0 rfl)
  have hTay : (fun t : ℝ => actPhi S Q hj c (βL t) - 1 / 2 * actForm S Q hj c (βL t) (βL t)) =o[𝓝 0]
      (fun t => t ^ 2) := by
    have hcube : (fun t : ℝ => ‖βL t‖ ^ 3) =O[𝓝 0] (fun t => t ^ 3) := by
      have := hβO.norm_left.pow 3
      simpa using this
    have h1 : (fun t : ℝ => actPhi S Q hj c (βL t) - 1 / 2 * actForm S Q hj c (βL t) (βL t)) =O[𝓝 0]
        (fun t => ‖βL t‖ ^ 3) :=
      IsBigO.of_bound C ((hβ0.eventually hT).mono fun t ht => by
        rw [norm_pow, norm_norm]; exact ht)
    exact (h1.trans hcube).trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3))
  have hQ := quad_along (fun u => actForm S Q hj c u u) (by positivity : (0 : ℝ) ≤ 2 *
    ‖iteratedFDeriv ℂ 2 (actPhi S Q hj c) 0‖) (fun z u => actForm_smul S Q hj c z u)
    (fun u v => actForm_sub_le S Q hj c u v) hlin
  -- `A(e^{ia₀tX}) = ½t²⟨∂X, ∂X⟩ + O(t³)`
  have hexp : ∀ t : ℝ, AverageHolo.moveC oneC (compB0 S Q hj X t) =
      expMul (aC (zoneT S Q univ j hj)) ((t : ℂ) • X) oneC := fun t => by
    funext μ x
    simp only [AverageHolo.moveC, compB0, expMul, Pi.smul_apply, smul_smul, mul_assoc]
  have hAct : (fun t : ℝ => action (AverageHolo.moveC oneC (compB0 S Q hj X t)) -
      1 / 2 * ((t : ℂ) ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) X)) =o[𝓝 0] (fun t => t ^ 2) := by
    have hb : ∀ t : ℝ, |t| ≤ 1 → ‖action (AverageHolo.moveC oneC (compB0 S Q hj X t)) -
        1 / 2 * ((t : ℂ) ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) X)‖ ≤
        ((Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
          ((4 * ‖aC (zoneT S Q univ j hj)‖ * ‖X‖) ^ 3 * Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖ * ‖X‖))) *
          |t| ^ 3 := fun t ht => by
      rw [hexp, ← curvEnergy_smul]
      refine (action_one_expansion (aC (zoneT S Q univ j hj)) (aC_ne _) _).trans ?_
      have hn : ‖(t : ℂ) • X‖ = |t| * ‖X‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      rw [hn]
      have hk : (0 : ℝ) ≤ (Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) := by positivity
      have e1 : (4 * ‖aC (zoneT S Q univ j hj)‖ * (|t| * ‖X‖)) ^ 3 =
          (4 * ‖aC (zoneT S Q univ j hj)‖ * ‖X‖) ^ 3 * |t| ^ 3 := by ring
      have e2 : Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖ * (|t| * ‖X‖)) ≤
          Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖ * ‖X‖) := Real.exp_le_exp.2 (by
        have : |t| * ‖X‖ ≤ ‖X‖ := mul_le_of_le_one_left (norm_nonneg _) ht
        exact mul_le_mul_of_nonneg_left this (by positivity))
      rw [e1]
      calc _ ≤ (Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
            ((4 * ‖aC (zoneT S Q univ j hj)‖ * ‖X‖) ^ 3 * |t| ^ 3 *
              Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖ * ‖X‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) hk
        _ = _ := by ring
    have hO : (fun t : ℝ => action (AverageHolo.moveC oneC (compB0 S Q hj X t)) -
        1 / 2 * ((t : ℂ) ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) X)) =O[𝓝 0] (fun t => t ^ 3) := by
      refine IsBigO.of_bound ((Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
          ((4 * ‖aC (zoneT S Q univ j hj)‖ * ‖X‖) ^ 3 * Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖ * ‖X‖))) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [Real.norm_eq_abs, abs_pow]
      exact hb t ht.le
    exact hO.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3))
  -- the minimality
  have hmin := comp_minimal S Q hj hGc hconn haV hr c X hX
  have hle : ∀ᶠ t : ℝ in 𝓝 0, (1 / 2 * ((actForm S Q hj c B B).re - (curvEnergy (aC (zoneT S Q univ j hj)) X).re)) *
      t ^ 2 ≤ -((actPhi S Q hj c (βL t) - 1 / 2 * actForm S Q hj c (βL t) (βL t)) -
        (action (AverageHolo.moveC oneC (compB0 S Q hj X t)) -
          1 / 2 * ((t : ℂ) ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) X)) +
        1 / 2 * (actForm S Q hj c (βL t) (βL t) - (t : ℂ) ^ 2 * actForm S Q hj c B B)).re := by
    filter_upwards [hmin] with t ht
    obtain ⟨hreal, -, hm⟩ := ht
    have hβ : (fun b => ((βL t b : G.lieCSubmodule hG) : Mat)) = compData S Q hj X t :=
      funext fun cb => piProj_self hG (G.lie_subset_lieC (hreal cb))
    have hA : actPhi S Q hj c (βL t) = action (zoneC S Q hj c (compData S Q hj X t)) := by
      show action (zoneEc c (fun b => ((βL t b : G.lieCSubmodule hG) : Mat))) =
        action ((zoneEc c (compData S Q hj X t)).gauge (zoneU S Q hj c (compData S Q hj X t)))
      rw [action_gauge, hβ]
    have e : ((actPhi S Q hj c (βL t) - 1 / 2 * actForm S Q hj c (βL t) (βL t)) -
        (action (AverageHolo.moveC oneC (compB0 S Q hj X t)) -
          1 / 2 * ((t : ℂ) ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) X)) +
        1 / 2 * (actForm S Q hj c (βL t) (βL t) - (t : ℂ) ^ 2 * actForm S Q hj c B B)) =
        (actPhi S Q hj c (βL t) - action (AverageHolo.moveC oneC (compB0 S Q hj X t))) -
          1 / 2 * (t : ℂ) ^ 2 * (actForm S Q hj c B B - curvEnergy (aC (zoneT S Q univ j hj)) X) := by ring
    rw [e, Complex.sub_re, Complex.sub_re, hA]
    have ht2 : ((1 / 2 * (t : ℂ) ^ 2 * (actForm S Q hj c B B - curvEnergy (aC (zoneT S Q univ j hj)) X)).re) =
        1 / 2 * t ^ 2 * ((actForm S Q hj c B B).re - (curvEnergy (aC (zoneT S Q univ j hj)) X).re) := by
      rw [← Complex.ofReal_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, Complex.sub_re]
    rw [ht2]
    have hmm : 0 ≤ (action (AverageHolo.moveC oneC (compB0 S Q hj X t))).re -
        (action (zoneC S Q hj c (compData S Q hj X t))).re := sub_nonneg.2 hm
    linarith only [hmm, show 1 / 2 * ((actForm S Q hj c B B).re - (curvEnergy (aC (zoneT S Q univ j hj)) X).re) *
      t ^ 2 = 1 / 2 * t ^ 2 * ((actForm S Q hj c B B).re - (curvEnergy (aC (zoneT S Q univ j hj)) X).re) by ring]
  have hc : (fun t : ℝ => (actPhi S Q hj c (βL t) - 1 / 2 * actForm S Q hj c (βL t) (βL t)) -
      (action (AverageHolo.moveC oneC (compB0 S Q hj X t)) -
        1 / 2 * ((t : ℂ) ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) X)) +
      1 / 2 * (actForm S Q hj c (βL t) (βL t) - (t : ℂ) ^ 2 * actForm S Q hj c B B)) =o[𝓝 0]
      (fun t => t ^ 2) := (hTay.sub hAct).add (hQ.const_mul_left (1 / 2 : ℂ))
  have ho : (fun t : ℝ => -((actPhi S Q hj c (βL t) - 1 / 2 * actForm S Q hj c (βL t) (βL t)) -
      (action (AverageHolo.moveC oneC (compB0 S Q hj X t)) -
        1 / 2 * ((t : ℂ) ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) X)) +
      1 / 2 * (actForm S Q hj c (βL t) (βL t) - (t : ℂ) ^ 2 * actForm S Q hj c B B)).re) =o[𝓝 0]
      (fun t => t ^ 2) := by
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)).trans_isLittleO hc
    rw [one_mul, norm_neg, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have := coeff_le_of_littleO hle ho
  linarith only [this]

end RetainedSmallField
end CoreLean

end
