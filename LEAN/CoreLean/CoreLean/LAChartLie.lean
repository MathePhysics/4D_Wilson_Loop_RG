module

public import CoreLean.LP4Gb
public import CoreLean.LP4Rep
public import CoreLean.LACritDefs
public import CoreLean.LAChartDefs
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

@[expose] public section

/-! # The charts of `lem:layer-pair` have their values in `𝔤^c` and `G^c`

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": the critical configuration
`𝐔^Y = e^{ia₀𝓗(𝔟_B)}U₀` of a chart and its transports `T = w_B^{−1}W(y, ·)` lie in `G^c`, so the currents `J(𝐔^Y)`
and the transported forms `A^T = Ad_T A` (for `A` in `𝔤^c`) lie in `𝔤^c`.
* `chart_lieC`: `𝓗(𝔟_B) ∈ 𝔤^c` (the move clause of the chart at the deviation `B` of `𝐕 = e^{ia₀A'}U`, which lies in
  `𝔤^c` by `layerPair_v_pairV`), hence `𝐔^Y ∈ G^c` (`moveC_mem_complexified`, `U₀` in `G`); `w_B ∈ G^c`
  (`layerPair_v_pairV`) and `W(y, x) ∈ G^c` (`supported_W_Gc`, with the geometry of `T_Y`, `layerPair_TY_facts`, and
  the bounds of `U`, `A'` read in `T_Y`, `layerPair_hyps`, `chart_small`), hence `T(x) ∈ G^c`.
* `transA_mem_lieC`: `A^T ∈ 𝔤^c` for transports in `G^c` (`Ad_mem_lieC`).
* `chart_lieC`, `transA_mem_lieC`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages WalkLocal LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The values of a chart lie in `𝔤^c` and `G^c`** (see the module documentation). -/
theorem chart_lieC (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cG : ℝ, 0 < cG ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cG →
    ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ)) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
    ∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U V,
      (∀ μ x, d.field μ x ∈ G.lieC) ∧ (∀ μ x, d.critical μ x ∈ G.complexified) ∧
        ∀ x, d.transport x ∈ G.complexified := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cA, K, hcA, -, hPair⟩ := layerPair_v_pairV G hG hGc hconn R₀ P₀ hP₀ (cax := 1) one_pos
  obtain ⟨cW, hcW, hWG⟩ := supported_W_Gc G hG hGc hComplex (hS R₀) hh
  refine ⟨min cA cW, lt_min hcA hcW, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV hPl0 hA0 d
  -- the deviation, `w_B`, and the field
  obtain ⟨hw, -, -, -, hBl, -⟩ := hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁
    (hsmall.trans (min_le_left _ _)) U V A' hUG hA'l hV hPl0 hA0
  have hHl : ∀ μ x, d.field μ x ∈ G.lieC := by
    obtain ⟨-, -, hAll⟩ := d.move
    exact (hAll _ d.small hBl).2.1
  have hU₀G : LatticeKappa.IsGField G (supportedConfigValue TY Yf d.U₀) :=
    supportedConfigValue_isGField TY G Yf d.U₀ d.minimal.2.1.1
  have hcrit : ∀ μ x, d.critical μ x ∈ G.complexified := fun μ x =>
    moveC_mem_complexified hComplex _ hU₀G _ (fun μ' x' => (G.lieCSubmodule hG).smul_mem _ (hHl μ' x')) μ x
  refine ⟨hHl, hcrit, fun x => ?_⟩
  -- the transports `T(x) = w_B(x)⁻¹W(y, x)`
  have hSame' := hSame
  obtain ⟨-, -, e_R₂, -⟩ := hSame'
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; omega
  obtain ⟨hcol, hRM, hmT, hmM2⟩ := layerPair_TY_facts S n Q hn h27 hmc hM Y hY Ys hYs hR₂2 hϱ
  have hTh : hS TY = hS R₀ := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  obtain ⟨hPl, hA⟩ := layerPair_hyps S n Q hn h27 hmc Y Ys U A' α₀ α₁ hPl0 hA0
  obtain ⟨hc1, hc2⟩ := chart_small (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L) hmM2 hα₀.le hα₁.le
    (hsmall.trans (min_le_right _ _))
  subst hV
  have hW := hWG TY hTh hmT Yf hcol hRM U hUG A' hA'l α₀ α₁ hα₀.le hα₁ hc1 hc2 hPl hA x
  exact G.complexified.mul_mem (G.complexified.inv_mem ((hw d).2.1 x)) hW

end CoreLean.RetainedSmallField

namespace CoreLean.RetainedUnit

variable {N : ℕ}

/-- **`A^T ∈ 𝔤^c`** for transports `T` in `G^c` and `A` in `𝔤^c`. -/
theorem transA_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (S : Lattices.SeqDom) (n : ℕ)
    {Tr : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hTr : ∀ x, Tr x ∈ G.complexified)
    {A : Form1 N (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k n)} (hA : ∀ ν z, A ν z ∈ G.lieC) :
    ∀ ν z, transA S n Tr A ν z ∈ G.lieC := fun ν z =>
  GaugeGroup.Ad_mem_lieC hG (hTr _) (hA ν z)

end CoreLean.RetainedUnit
