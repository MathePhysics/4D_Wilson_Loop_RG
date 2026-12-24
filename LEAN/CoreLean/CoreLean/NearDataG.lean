module

public import CoreLean.NearDataFT
public import CoreLean.NearDataSecond

@[expose] public section

/-! # `lem:near-data-differences`: Cauchy's estimates for `F_c`

Proof of `lem:near-data-differences`, "The average as a function of the field": "Cauchy's estimate on the polydisc gives
`‖DF_c(X)Y‖ ⩽ 2a_j‖Y‖_∞/r_F` and `‖D²F_c(X)(Y, Y')‖ ⩽ 8a_j²‖Y‖_∞‖Y'‖_∞/r_F²` … Since `F_c(0) = 0`,
`‖B(c)‖ = ‖F_c(A)‖ ⩽ 2a_j‖A‖_∞/r_F`."

`F(0) = 0` (`nearF_zero`: the moved configuration is the trivial one, whose averages are `id`, `nearOne_layerData`).
With the numbers `c, K` of `nearF_facts` and `L = 2h₀ + 1`, the radius `s = min(c/L, log 2/(2(K + 1)L))` has `Ls ⩽ c`
and `K·Ls < log 2`; so `G(Y) = F(Y)(c)` is holomorphic on the ball `a_j‖Y‖_∞ < s` and bounded there by `M = K·Ls`, and
Cauchy's estimates on the ball of the radius `R = s/a_j` (`norm_le_of_zero`, `norm_sub_le_of_ball`,
`ball_second_diff_le`) give, at points with `a_j‖xᵢ‖_∞ ⩽ s₀ = s/4`, with `C = 2KL + 8KL/s` (`nearF_cauchy`):
`‖F(x₁)(c)‖ ⩽ Ca_j‖x₁‖`, `‖F(x₂)(c) − F(x₁)(c)‖ ⩽ Ca_j‖x₂ − x₁‖`, and
`‖F(x₄)(c) − F(x₂)(c) − F(x₃)(c) + F(x₁)(c)‖ ⩽ Ca_j² max(‖x₂ − x₁‖, ‖x₄ − x₃‖)‖x₄ − x₂‖ + Ca_j‖x₄ − x₂ − x₃ + x₁‖`.
* `nearOne_layerData`, `nearF_zero`, `nearF_cauchy`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The averages of the trivial configuration of the support are `id`. -/
theorem nearOne_layerData {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ)
    (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) (c : LBond (nearT S Q n k j hj)) :
    layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) c = 1 := by
  unfold layerData
  rw [nearOne_value, show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl, averaged_oneC]
  rfl

open Classical in
/-- **`F(0) = 0`.** -/
theorem nearF_zero {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (j : ℕ) (hj : j ≤ S.k) : nearF Q n k j hj 0 = 0 := by
  funext cb
  have hmove : supportMove (nearOne S Q n k j hj) (fun b => ((0 : NearData hG S Q n k j hj) b : Mat)) =
      nearOne S Q n k j hj := by
    funext b
    unfold supportMove
    simp [expU]
  unfold nearF supportDeviation
  split_ifs
  · unfold supportDeviationMatrix supportData
    rw [hmove, nearOne_layerData, inv_one, Units.val_one, mul_one, Logarithm.principalLog_one, smul_zero]
    rfl
  · rfl

open Classical in
/-- **Cauchy's estimates for `F_c`** (see the module documentation). -/
theorem nearF_cauchy (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ), n + 1 ≤ S.k → ∀ (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k)
      (cb : LBond (nearT S Q n k j hj)) (x₁ x₂ x₃ x₄ : NearData hG S Q n k j hj),
      sp S.L S.k j * ‖x₁‖ ≤ s₀ → sp S.L S.k j * ‖x₂‖ ≤ s₀ → sp S.L S.k j * ‖x₃‖ ≤ s₀ →
      sp S.L S.k j * ‖x₄‖ ≤ s₀ →
      ‖nearF Q n k j hj x₁ cb‖ ≤ C * (sp S.L S.k j * ‖x₁‖) ∧
      ‖nearF Q n k j hj x₂ cb - nearF Q n k j hj x₁ cb‖ ≤ C * (sp S.L S.k j * ‖x₂ - x₁‖) ∧
      ‖nearF Q n k j hj x₄ cb - nearF Q n k j hj x₂ cb - nearF Q n k j hj x₃ cb + nearF Q n k j hj x₁ cb‖ ≤
        C * (sp S.L S.k j ^ 2 * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ * ‖x₄ - x₂‖) + C * (sp S.L S.k j * ‖x₄ - x₂ - x₃ + x₁‖) := by
  obtain ⟨c, K, hc, hK, hF⟩ := nearF_facts G hG hGc h₀ hh
  set L : ℝ := 2 * h₀ + 1 with hLdef
  have hL : 0 < L := by positivity
  have hlog := Real.log_pos one_lt_two
  set s : ℝ := min (c / L) (Real.log 2 / (2 * (K + 1) * L)) with hsdef
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hLs : L * s ≤ c := by
    have := min_le_left (c / L) (Real.log 2 / (2 * (K + 1) * L))
    rw [← hsdef] at this
    calc L * s ≤ L * (c / L) := mul_le_mul_of_nonneg_left this hL.le
      _ = c := by field_simp
  have hKs : K * (L * s) < Real.log 2 := by
    have := min_le_right (c / L) (Real.log 2 / (2 * (K + 1) * L))
    rw [← hsdef] at this
    have h1 : L * s ≤ Real.log 2 / (2 * (K + 1)) := by
      calc L * s ≤ L * (Real.log 2 / (2 * (K + 1) * L)) := mul_le_mul_of_nonneg_left this hL.le
        _ = Real.log 2 / (2 * (K + 1)) := by field_simp
    have h2 : K * (Real.log 2 / (2 * (K + 1))) < Real.log 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [hlog, hK]
    calc K * (L * s) ≤ K * (Real.log 2 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK
      _ < Real.log 2 := h2
  refine ⟨s / 4, 2 * K * L + 8 * K * L / s, by positivity, by positivity, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj cb x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄
  have hSL : (S.L : ℝ) = L := by rw [hLdef, L_eq S, hSh]; push_cast; ring
  set a : ℝ := sp S.L S.k j with hadef
  have ha : 0 < a := Lattices.sp_pos S.Lpos j
  set R : ℝ := s / a with hRdef
  have hR : 0 < R := by positivity
  -- `G(Y) = F(Y)(c)`: holomorphic and bounded by `M = K·Ls` on the ball of the radius `R`
  set Gc : NearData hG S Q n k j hj → Mat := fun Y => nearF Q n k j hj Y cb with hGcdef
  have hball : ∀ Y ∈ ball (0 : NearData hG S Q n k j hj) R,
      AnalyticAt ℂ (nearF Q n k j hj) Y ∧ ‖nearF Q n k j hj Y‖ ≤ K * (L * s) := fun Y hY => by
    rw [mem_ball, dist_zero_right] at hY
    have haY : a * ‖Y‖ ≤ s := by
      have := mul_lt_mul_of_pos_left hY ha
      rw [hRdef, mul_div_cancel₀ _ ha.ne'] at this
      exact this.le
    obtain ⟨hA, hB, -⟩ := hF S Q hSh hR₂2 hM hϱ hmT n hn k j hj s hs (by rw [hSL]; exact hLs)
      (by rw [hSL]; exact hKs) Y haY
    exact ⟨hA, by rw [hSL] at hB; exact hB⟩
  have hGa : AnalyticOnNhd ℂ Gc (ball 0 R) := fun Y hY =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) cb).analyticAt _ |>.comp
      (hball Y hY).1
  have hGb : ∀ Y ∈ ball (0 : NearData hG S Q n k j hj) R, ‖Gc Y‖ ≤ K * (L * s) := fun Y hY =>
    (norm_le_pi_norm (nearF Q n k j hj Y) cb).trans (hball Y hY).2
  have hG0 : Gc 0 = 0 := by simp only [hGcdef, nearF_zero]; rfl
  -- the points lie in the ball of the radius `R/4`
  have hq : ∀ x : NearData hG S Q n k j hj, a * ‖x‖ ≤ s / 4 → ‖x‖ ≤ R / 4 := fun x hx => by
    rw [hRdef, div_div, le_div_iff₀ (by positivity)]
    linarith only [hx]
  have hM2 : 2 * (K * (L * s)) / R = 2 * K * L * a := by rw [hRdef]; field_simp
  have hM8 : 8 * (K * (L * s)) / R ^ 2 = 8 * K * L / s * a ^ 2 := by rw [hRdef]; field_simp
  have hC1 : 2 * K * L ≤ 2 * K * L + 8 * K * L / s := le_add_of_nonneg_right (by positivity)
  have hC2 : 8 * K * L / s ≤ 2 * K * L + 8 * K * L / s := le_add_of_nonneg_left (by positivity)
  have hx₁ : ‖x₁‖ ≤ R / 2 := by linarith only [hq x₁ h₁, hR]
  have hx₂ : ‖x₂‖ ≤ R / 2 := by linarith only [hq x₂ h₂, hR]
  refine ⟨?_, ?_, ?_⟩
  · have := CauchyBanach.norm_le_of_zero hR hGa.differentiableOn hGb hG0 hx₁
    rw [hM2] at this
    calc ‖Gc x₁‖ ≤ 2 * K * L * a * ‖x₁‖ := this
      _ = 2 * K * L * (a * ‖x₁‖) := by ring
      _ ≤ (2 * K * L + 8 * K * L / s) * (a * ‖x₁‖) := mul_le_mul_of_nonneg_right hC1 (by positivity)
  · have := CauchyBanach.norm_sub_le_of_ball hR hGa.differentiableOn hGb hx₁ hx₂
    rw [hM2] at this
    calc ‖Gc x₂ - Gc x₁‖ ≤ 2 * K * L * a * ‖x₂ - x₁‖ := this
      _ = 2 * K * L * (a * ‖x₂ - x₁‖) := by ring
      _ ≤ (2 * K * L + 8 * K * L / s) * (a * ‖x₂ - x₁‖) := mul_le_mul_of_nonneg_right hC1 (by positivity)
  · have := CauchyBanach.ball_second_diff_le hR hGa hGb (hq x₁ h₁) (hq x₂ h₂) (hq x₃ h₃) (hq x₄ h₄)
    rw [hM2, hM8] at this
    calc ‖Gc x₄ - Gc x₂ - Gc x₃ + Gc x₁‖
        ≤ 8 * K * L / s * a ^ 2 * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ * ‖x₄ - x₂‖ +
          2 * K * L * a * ‖x₄ - x₂ - x₃ + x₁‖ := this
      _ = 8 * K * L / s * (a ^ 2 * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ * ‖x₄ - x₂‖) +
          2 * K * L * (a * ‖x₄ - x₂ - x₃ + x₁‖) := by ring
      _ ≤ (2 * K * L + 8 * K * L / s) * (a ^ 2 * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ * ‖x₄ - x₂‖) +
          (2 * K * L + 8 * K * L / s) * (a * ‖x₄ - x₂ - x₃ + x₁‖) := by
        gcongr

end RetainedSmallField
end CoreLean

end
