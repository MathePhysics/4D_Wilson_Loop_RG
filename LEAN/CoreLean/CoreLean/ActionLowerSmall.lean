import CoreLean.ActionLowerData
import CoreLean.SFAnalytic
import CoreLean.CubeCovOne2
import CoreLean.NearDerivChart
import CoreLean.ActionPhi

/-! # The configuration of the chart and its averages near `id`

The configuration `C(B) = E(B)^{u(B)}` of the chart is analytic in the data at `0`, with `C(0) = id`
(`zoneC_analyticAt`, `zoneC_zero`), and so are its averages (`SFAnalytic.Mpow_analyticAt_active`, the cone conditions
holding at `id`, `qGood1_oneC`); hence for data near `0` the configuration and its averages lie in the ball of the
logarithm (`zoneC_near`), the hypotheses of `zone_lower_data`.
* `nn_size`, `zoneC_analyticAt`, `zoneC_zero`, `zoneC_near`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The levels below the last are large enough to average. -/
lemma nn_size (T : SeqDom) : ∀ l, l < T.k → 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
  intro l hl
  have hL := T.three_le_L
  have hh : 1 ≤ hS T := by have := L_eq T; omega
  unfold nn
  have hexp : 2 ≤ T.mT + (T.k - l) := by have := T.one_le_mT; omega
  calc 4 * hS T + 4 ≤ 2 * (2 * hS T + 1) ^ 2 := by nlinarith
    _ ≤ 2 * (2 * hS T + 1) ^ (T.mT + (T.k - l)) :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hexp)

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

lemma zoneU_zero (c : ZoneChart S Q univ j hj) : zoneU S Q hj c 0 = fun _ => 1 := c.move.2.1

lemma zoneC_zero (c : ZoneChart S Q univ j hj) : zoneC S Q hj c 0 = oneC := by
  funext μ x
  have hE : zoneEc c (0 : LBond (zoneT S Q univ j hj) → Mat) μ x = 1 := by
    show zoneE (S := S) c 0 μ x = 1
    rw [zoneE_eq_expMul, zoneH_zero]
    simp [expMul, oneC]
  simp only [zoneC, Config.gauge, zoneU_zero, hE, mul_one, _root_.inv_one, oneC]

lemma zoneC_analyticAt (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))) :
    AnalyticAt ℂ (fun B : LBond (zoneT S Q univ j hj) → Mat => ((zoneC S Q hj c B μ x : Matˣ) : Mat)) 0 := by
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, hu, -⟩ := hAll 0 (by rw [norm_zero]; exact hr) (fun _ => (G.lieCSubmodule hG).zero_mem)
  have hH := zoneH_analyticAt (c := c) (B := 0) (by rw [norm_zero]; exact hr) (fun _ => (G.lieCSubmodule hG).zero_mem)
  have hval : (fun B : LBond (zoneT S Q univ j hj) → Mat => ((zoneC S Q hj c B μ x : Matˣ) : Mat)) =
      fun B => ((zoneU S Q hj c B x : Matˣ) : Mat) *
        (NormedSpace.exp ((Complex.I * aC (zoneT S Q univ j hj)) • zoneH c B μ x) * 1) *
        (((zoneU S Q hj c B (x + unit _ μ))⁻¹ : Matˣ) : Mat) := by
    funext B
    have hE : zoneEc c B = expMul (aC (zoneT S Q univ j hj)) (zoneH c B) oneC := zoneE_eq_expMul S Q hj c B
    simp only [zoneC, Config.gauge, Units.val_mul, hE, expMul, oneC, Units.val_one, expU_val]
  rw [hval]
  have hHx : AnalyticAt ℂ (fun B : LBond (zoneT S Q univ j hj) → Mat => zoneH c B μ x) 0 := by
    have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) => Mat) x
      |>.comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Mat) μ)).analyticAt (zoneH c 0)
    exact this.comp hH
  have hexp : AnalyticAt ℂ (fun B : LBond (zoneT S Q univ j hj) → Mat =>
      NormedSpace.exp ((Complex.I * aC (zoneT S Q univ j hj)) • zoneH c B μ x) * 1) 0 :=
    ((NormedSpace.exp_analytic _).comp_of_eq (hHx.fun_const_smul (c := Complex.I * aC (zoneT S Q univ j hj))) rfl).fun_mul
      analyticAt_const
  exact ((hu x).1.fun_mul hexp).fun_mul (RelativeAverage.inv_analyticAt (hu _).1)

/-- **For data near `0` the configuration of the chart and its averages lie in the ball of the logarithm.** -/
theorem zoneC_near (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q) :
    ∀ᶠ B in 𝓝 (0 : LBond (zoneT S Q univ j hj) → Mat),
      (∀ μ x, ‖((zoneC S Q hj c B μ x : Matˣ) : Mat) - 1‖ < 1) ∧
      ∀ l < j, ∀ (κ : Fin 4)
        (z : Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (l + 1))),
        ‖((Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
          (fun W => LogM (W : Mat)) (zoneC S Q hj c B) (l + 1) κ z : Matˣ) : Mat) - 1‖ < 1 := by
  refine Filter.Eventually.and ?_ ?_
  · refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => ?_
    have hc := (zoneC_analyticAt S Q hj c hr μ x).continuousAt
    rw [ContinuousAt, zoneC_zero] at hc
    have := hc (ball_mem_nhds (1 : Mat) one_pos)
    filter_upwards [this] with B hB
    have hB' : ((zoneC S Q hj c B μ x : Matˣ) : Mat) ∈ ball (1 : Mat) 1 := hB
    rwa [mem_ball, dist_eq_norm] at hB'
  · have hlev : ∀ l < j, ∀ κ (z : Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
        (zoneT S Q univ j hj).k (l + 1))), ∀ᶠ B in 𝓝 (0 : LBond (zoneT S Q univ j hj) → Mat),
        ‖((Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
          (fun W => LogM (W : Mat)) (zoneC S Q hj c B) (l + 1) κ z : Matˣ) : Mat) - 1‖ < 1 := by
      intro l hl κ z
      have han := SFAnalytic.Mpow_analyticAt_active (U := fun B => zoneC S Q hj c B) (p₀ := 0)
        (fun μ x => zoneC_analyticAt S Q hj c hr μ x) (nn_size (zoneT S Q univ j hj)) (l + 1)
        (by have : j ≤ (zoneT S Q univ j hj).k := hj; omega) κ z (by
          rw [zoneC_zero]; exact qGood1_oneC _ _ _ _ _ _)
      have hc := han.continuousAt
      rw [ContinuousAt] at hc
      simp only [zoneC_zero, LevelsBridge.mpow_oneC] at hc
      have := hc (ball_mem_nhds (1 : Mat) one_pos)
      filter_upwards [this] with B hB
      have hB' : ((Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
          (fun W => LogM (W : Mat)) (zoneC S Q hj c B) (l + 1) κ z : Matˣ) : Mat) ∈ ball (((oneC (N := N)
          (n := nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (l + 1)) κ z : Matˣ)
          : Mat)) 1 := hB
      rw [mem_ball, dist_eq_norm] at hB'
      simpa [oneC] using hB'
    have hall : ∀ᶠ B in 𝓝 (0 : LBond (zoneT S Q univ j hj) → Mat), ∀ l : Fin j, ∀ κ (z : Site (nn
        (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (l.val + 1))),
        ‖((Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
          (fun W => LogM (W : Mat)) (zoneC S Q hj c B) (l.val + 1) κ z : Matˣ) : Mat) - 1‖ < 1 :=
      Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun κ => Filter.eventually_all.2 fun z =>
        hlev l.val l.isLt κ z
    filter_upwards [hall] with B hB
    intro l hl κ z
    exact hB ⟨l, hl⟩ κ z

end RetainedSmallField
end CoreLean

end
