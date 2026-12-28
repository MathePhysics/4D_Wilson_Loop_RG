module

public import CoreLean.P3B30b
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.LocalUnitsUnits
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(vi), LPV3a: `B ∈ 𝔤^c` in the setting of the statement

`supportDeviation_bound_lieC` on the localised sequence `T_Y`, with the facts of `layerPair_TY_facts` and
`layerPair_hyps`, for `L^{m_M}(α₀ + α₁)` small, as in the proof of `layerPair_i`.
* `vi_dev_lieC`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`B ∈ 𝔤^c` in the setting of the statement** (see the module documentation). -/
theorem vi_dev_lieC (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → 2 ≤ Q.P.R₂ →
      Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c →
    ∀ (U : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
      ∀ c', supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A') c' ∈ G.lieC := by
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c19, K19, hc19, hK19, hDev⟩ := supportDeviation_bound_lieC G hG hGc h hh
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min c19 (Real.log 2 / (2 * (K19 + 1))), lt_min hc19 (by positivity), ?_⟩
  intro S n Q hSL hR₂2 hϱ hn h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U A' hUG hA'lie hPl0 hA0
  obtain ⟨hcol, hRM, hmT, hmM2⟩ := layerPair_TY_facts S n Q hn h27 hmc hM Y hY Ys hYs hR₂2 hϱ
  have hTh : hS TY = h := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  obtain ⟨hPl, hA⟩ := layerPair_hyps S n Q hn h27 hmc Y Ys U A' α₀ α₁ hPl0 hA0
  obtain ⟨hα₀s, hα₁s⟩ := chart_small (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L) hmM2 hα₀.le hα₁.le hsmall
  have hc1 : min c19 (Real.log 2 / (2 * (K19 + 1))) ≤ c19 := min_le_left _ _
  have hc2 : min c19 (Real.log 2 / (2 * (K19 + 1))) ≤ Real.log 2 / (2 * (K19 + 1)) := min_le_right _ _
  have hK19L : K19 * (((TY.L : ℕ) : ℝ) * α₁) < Real.log 2 := by
    change K19 * ((S.L : ℝ) * α₁) < Real.log 2
    have h1 : K19 * ((S.L : ℝ) * α₁) ≤ (K19 + 1) * (Real.log 2 / (2 * (K19 + 1))) :=
      mul_le_mul (by linarith) (hα₁s.trans hc2) (by positivity) (by positivity)
    have h2 : (K19 + 1) * (Real.log 2 / (2 * (K19 + 1))) = Real.log 2 / 2 := by field_simp
    linarith
  obtain ⟨-, -, hBlie⟩ := hDev SY Q.P Q.m₁_le Ys hTh hcol hRM hmT U hUG A' hA'lie α₀ α₁ hα₀.le hα₁
    (hα₀s.trans hc1) (hα₁s.trans hc1) hK19L hPl hA
  exact hBlie

end RetainedSmallField
end CoreLean

end
