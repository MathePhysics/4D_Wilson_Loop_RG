module

public import CoreLean.RemRowsSmall

@[expose] public section

/-! # The data of the step are small on a ball about `A = 0`

The proof of `lem:remainder-local`: "`‖𝔟‖_{∞,(-1)} = ‖B'‖_∞ ≤ Cr_*`", and the conditions of
`prop:parameter-field`(iii) and of the critical solution (`e^{112κ₁}‖𝔟‖ ≤ c₁₂`, the balls of the fixed points) hold for
`c_rl` small. Near `A = 0` (the form of (i) proved here) these are continuity statements:
* `rows_small_ball`: on a ball about `0`, `‖C(gA)‖ < a₇`, `(1 + K)‖gA‖ ≤ a₇` and the layer norm of the rows `PΛB'(gA)`
  is less than any given `η > 0` (`rows_layerNorm_le`, the bound vanishing at `A = 0`);
* `pf_small_eta`: the four conditions on the layer norm `x` of the data hold for `0 ≤ x < η`, if the radii are
  positive. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete RemainderLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **On a ball about `A = 0` the rows `PΛB'(gA)` are as small as we please.** -/
theorem rows_small_ball (hG : G.LieInput) (S : SeqDom) (n : ℕ) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k)
    (hrM : 0 < rM) (g : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖A‖ < ρ →
      ‖σ.Cmap ((g : ℂ) • A)‖ < a7 (hS S) rM ∧
      (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM ∧
      ∀ Ω : Set (Tor (ellT S.L S.mT)), retainedLinearisingLayerNorm (S := oldSeq S n) Ω (fun _ => 1)
        (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) <
        η := by
  set K := 2 * Lr (hS S) ^ 3 * Cul (hS S) rM
  set P := ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖
  have ha7 := a7_pos (h := hS S) hrM
  have hf : Continuous fun A : Form1 N (nn (hS S) S.mT S.k n) =>
      P * ((1 + K) * ‖(g : ℂ) • A‖ + K * ((1 + K) * ‖(g : ℂ) • A‖) ^ 2) := by fun_prop
  have hc : Continuous fun A : Form1 N (nn (hS S) S.mT S.k n) => (1 + K) * ‖(g : ℂ) • A‖ := by fun_prop
  have e1 : ∀ᶠ A in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)),
      P * ((1 + K) * ‖(g : ℂ) • A‖ + K * ((1 + K) * ‖(g : ℂ) • A‖) ^ 2) < η :=
    hf.continuousAt.eventually_lt continuousAt_const (by simpa using hη)
  have e2 : ∀ᶠ A in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)), (1 + K) * ‖(g : ℂ) • A‖ < a7 (hS S) rM :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using ha7)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨ρ, hρ, fun A hA => ?_⟩
  obtain ⟨h1, h2⟩ := hball (show dist A 0 < ρ by rwa [dist_zero_right])
  have hB : (1 + K) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM := h2.le
  exact ⟨(norm_Cmap_le σ hh hmT hj hrM _).trans_lt h2, hB,
    fun Ω => (rows_layerNorm_le hG S n σ hh hmT hj hrM _ hB).trans_lt h1⟩

/-- **The conditions on the layer norm `x` of the data** of `prop:parameter-field`(iii) (`E₁₁₂x ≤ c₁₂`) and of the
critical solution (`paramField_one_eq_critical`) hold for `0 ≤ x < η`. -/
theorem pf_small_eta {C E16 E112 Γ c₁₂ a₃ a₄ a₅ Rd : ℝ} (hc : 0 < c₁₂) (h3 : 0 < a₃) (h4 : 0 < a₄) (h5 : 0 < a₅)
    (hR : 0 < Rd) :
    ∃ η > 0, ∀ x : ℝ, 0 ≤ x → x < η →
      E112 * x ≤ c₁₂ ∧ C * E16 * x ≤ min a₄ a₅ ∧
      C * E112 * (Γ * (C * E16 * x) + (C * E16 * x) ^ 2) ≤ a₄ ∧
      C * E112 * (Γ * (C * E16 * x) + (C * E16 * x) ^ 2) + C * E16 * x < min a₃ Rd := by
  have e1 : ∀ᶠ x in 𝓝 (0 : ℝ), E112 * x < c₁₂ :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa using hc)
  have e2 : ∀ᶠ x in 𝓝 (0 : ℝ), C * E16 * x < min a₄ a₅ :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using lt_min h4 h5)
  have hq : Continuous fun x : ℝ => C * E112 * (Γ * (C * E16 * x) + (C * E16 * x) ^ 2) := by fun_prop
  have e3 : ∀ᶠ x in 𝓝 (0 : ℝ), C * E112 * (Γ * (C * E16 * x) + (C * E16 * x) ^ 2) < a₄ :=
    hq.continuousAt.eventually_lt continuousAt_const (by simpa using h4)
  have hq' : Continuous fun x : ℝ => C * E112 * (Γ * (C * E16 * x) + (C * E16 * x) ^ 2) + C * E16 * x := by
    fun_prop
  have e4 : ∀ᶠ x in 𝓝 (0 : ℝ), C * E112 * (Γ * (C * E16 * x) + (C * E16 * x) ^ 2) + C * E16 * x < min a₃ Rd :=
    hq'.continuousAt.eventually_lt continuousAt_const (by simpa using lt_min h3 hR)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨η, hη, fun x hx hxη => ?_⟩
  obtain ⟨h1, h2, h3', h4'⟩ := hball (show dist x 0 < η by rwa [Real.dist_0_eq_abs, abs_of_nonneg hx])
  exact ⟨h1.le, h2.le, h3'.le, h4'⟩

end RetainedUnit
end CoreLean
