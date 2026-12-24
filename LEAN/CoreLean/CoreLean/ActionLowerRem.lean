module

public import CoreLean.ActionLowerSmall
public import CoreLean.RemainderLink

@[expose] public section

/-! # The constraint of the logarithm of the configuration of the chart

With `Y(B) ≔ a₀^{−1}i^{−1}Log C(B)`, the configuration of the chart is `C(B) = e^{ia₀Y(B)}`, its relative averages
are the data: `B^{(j)}(a₀Y(B))(c) = B(c)` at every bond of the layer for `B` near `0` (`zone_remMap`), and the least
action is `Φ(B) = A(e^{ia₀Y(B)})` (`actPhi_eq_Y`). The remainder `𝖢 = B^{(j)} − a_cQ` of the relative averages at
`id` vanishes to the first order (`Cseq_isLittleO_oneC`).
* `zoneY`, `zone_remMap`, `actPhi_eq_Y`, `Cseq_isLittleO_oneC`. -/

open Set Filter Topology Metric Asymptotics
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- `Y(B) = a₀^{−1}i^{−1}Log C(B)`. -/
def zoneY (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) :
    Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)) :=
  (aC (zoneT S Q univ j hj))⁻¹ • zoneB0 S Q hj c B

lemma aC_smul_zoneY (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) :
    aC (zoneT S Q univ j hj) • zoneY S Q hj c B = zoneB0 S Q hj c B := by
  unfold zoneY; rw [smul_smul, mul_inv_cancel₀ (aC_ne _), one_smul]

/-- **The relative averages of `a₀Y(B)` are the data** for `B` near `0`. -/
theorem zone_remMap (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) :
    ∀ᶠ B in 𝓝 (0 : LBond (zoneT S Q univ j hj) → Mat), (∀ cb, B cb ∈ G.lieC) →
      ∀ cb, remMap (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb (zoneY S Q hj c B) =
        B cb := by
  have hr2 : 0 < min (Q.P.C_d * cubeEps S Q) (Real.log 2) := lt_min hr (Real.log_pos one_lt_two)
  filter_upwards [zoneC_near S Q hj c hr, ball_mem_nhds _ hr2] with B hB hBb hBl cb
  rw [mem_ball, dist_zero_right] at hBb
  have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := hBb.trans_le (min_le_left _ _)
  have hcb : ‖B cb‖ < Real.log 2 := (norm_le_pi_norm B cb).trans_lt (hBb.trans_le (min_le_right _ _))
  have h := zone_lower_data S Q hj c hj1 hBr hBl hB.1 hB.2 cb
  unfold remMap
  rw [aC_smul_zoneY, h, LogM_exp (by rwa [norm_smul, Complex.norm_I, one_mul]), smul_smul, one_div,
    inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- **`Φ(B) = A(e^{ia₀Y(B)})`** where `C(B)` lies in the ball of the logarithm. -/
theorem actPhi_eq_Y (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
    (hC : ∀ μ x, ‖((zoneC S Q hj c (dataL hG _ B) μ x : Matˣ) : Mat) - 1‖ < 1) :
    actPhi S Q hj c B = action (expMul (aC (zoneT S Q univ j hj)) (zoneY S Q hj c (dataL hG _ B)) oneC) := by
  have h1 : actPhi S Q hj c B = action (zoneC S Q hj c (dataL hG _ B)) := by
    show action (zoneEc c (dataL hG _ B)) = action ((zoneEc c (dataL hG _ B)).gauge (zoneU S Q hj c (dataL hG _ B)))
    rw [action_gauge]
  rw [h1, zoneC_eq_moveC S Q hj c _ hC]
  congr 1
  funext μ x
  simp only [AverageHolo.moveC, expMul, zoneY, Pi.smul_apply, smul_smul]
  congr 2
  rw [mul_assoc, mul_inv_cancel₀ (aC_ne _), mul_one]

omit [NeZero N] in
/-- **The remainder of the relative averages at `id` vanishes to the first order.** -/
theorem Cseq_isLittleO_oneC (T : SeqDom) (cb : LBond T) :
    (RemainderLink.Cseq T (fun _ => True) (fun W => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 T)) cb)
      =o[𝓝 0] (fun A => A) := by
  have h := RemainderLink.Cseq_hasFDerivAt T (fun _ => True) (fun W => LogM (W : Mat))
    (oneC : Config N (SequenceAverages.N0 T))
    (fun l _ => by
      rw [LevelsBridge.mpow_oneC]
      exact RemainderLink.diffLevel_of_good (fun y => goodAt_oneC _ _) (fun y μ => loopsGood_oneC _ _ _)) cb
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h
  simpa [RemainderLink.Cseq_zero] using h

end RetainedSmallField
end CoreLean

end
