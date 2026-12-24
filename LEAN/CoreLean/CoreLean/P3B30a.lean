module

public import CoreLean.P3B29f
public import CoreLean.P3B28b
public import CoreLean.P3B27c
public import CoreLean.P3B29c

@[expose] public section

/-! # `lem:layer-pair`(i), P3B30a: the holomorphy and the real clause at a chart

For a chart `d` at `𝐔 = e^{ia₀A'}U` with the small-field hypotheses on the support, `𝐔^Y` and `T` are holomorphic
in `A'` (P3B26b, P3B26c, P3B27c, P3B28b), and for `A'` with values in `𝔤` they are `G`-valued (P3B29c–f).
* `chart_analytic_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The holomorphy and the real clause at a chart** (see the module documentation). -/
theorem chart_analytic_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Q : SeqDom} {P : DerivedConstants hG Q.L}
      {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
      {U : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
      (A' : supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) → Mat)
      (d : SupportChart hG Q P hm Y U (supportMove U A')),
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      hS T = h → 2 ≤ T.mT → SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM →
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ Yf) μ ν x →
        hs ((plaq (supportedConfigValue T Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T Yf), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ Yf) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∀ {α : ℝ}, 0 ≤ α → (T.L : ℝ) ^ 2 * α ≤ c → SupportedRegularField T hG Yf d.U₀ α →
      (∀ c', supportDeviation hG Q P hm Y U (supportMove U A') c' ∈ G.lieC) →
      ‖supportDeviation hG Q P hm Y U (supportMove U A')‖ ≤ c →
      (T.L : ℝ) * (P.Cmm * ‖supportDeviation hG Q P hm Y U (supportMove U A')‖) ≤ c →
      (∀ μ x, AnalyticAt ℂ (fun A'' : supportBondSet T Yf → Mat =>
          ((d.criticalAt (supportMove U A'') μ x : Matˣ) : Mat)) A') ∧
        (∀ x, AnalyticAt ℂ (fun A'' : supportBondSet T Yf → Mat =>
          ((d.transportAt (supportMove U A'') x : Matˣ) : Mat)) A') ∧
        ((∀ b, A' b ∈ G.lie) →
          (∀ b : supportBondSet T Yf, d.critical b.val.1 b.val.2 ∈ G.carrier) ∧ ∀ x, d.transport x ∈ G.carrier) := by
  obtain ⟨cD, hcD, hD⟩ := supported_data_analyticAt G hG hGc h hh
  obtain ⟨cWa, hcWa, hWa⟩ := supported_W_analyticAt G hG hGc h hh
  obtain ⟨cR, hcR, hRd⟩ := supported_data_real G hG hGc h hh
  obtain ⟨cW, hcW, hWr⟩ := supported_W_real G hG hGc h hh
  obtain ⟨r, hr, hTr⟩ := chart_transport_analyticAt G hGc h hh
  obtain ⟨rB, hrB, hBr⟩ := supportDeviation_mem_lie G hGc
  obtain ⟨c, hc, k1, k2, k3, k4, k5, k6, k7⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ cD ∧ c ≤ cWa ∧ c ≤ cR ∧ c ≤ cW ∧
      c ≤ 2 * r ∧ c ≤ r / 2 ∧ c ≤ rB := by
    refine ⟨min (min (min cD cWa) (min cR cW)) (min (min (2 * r) (r / 2)) rB), by positivity, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, ?_⟩
  intro Q P hm Y U A' d T Yf hTh hmT hcol hRM hUG hA'lie α₀ α₁ hα₀ hα₁ hα₀c hα₁c hPl hA α hα hαc hreg hBlie
    hBn hBc
  have hDan := hD T hTh hmT Yf hcol hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ (hα₀c.trans k1) (hα₁c.trans k1) hPl hA
  have hBan := chart_deviation_analyticAt d A' rfl hDan
  have hWan := hWa T hTh hmT Yf hcol hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ (hα₀c.trans k2) (hα₁c.trans k2) hPl hA
  have hT := hTr d hTh hcol hRM hα (hαc.trans k5) hreg hBlie (hBc.trans k6) A' rfl hBan hWan
  refine ⟨fun μ x => chart_critical_analyticAt d A' rfl hBlie hBan μ x, fun x => (hT x).2.1, fun hreal => ?_⟩
  have hdata := hRd T hTh hmT Yf hcol hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ (hα₀c.trans k3) (hα₁c.trans k3) hPl hA hreal
  have hBreal := hBr d.defined hdata d.data_mem (hBn.trans k7)
  have hW := hWr T hTh hmT Yf hcol hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ (hα₀c.trans k4) (hα₁c.trans k4) hPl hA hreal
  exact chart_real d hBreal hW

end CoreLean.RetainedSmallField

end
