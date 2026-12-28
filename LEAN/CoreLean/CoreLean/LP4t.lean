module

public import CoreLean.LP4n
public import CoreLean.LP4s

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4t: `U(B) = 𝐕^{W}` along a holomorphic family covered by one chart

Let `dw` be a chart at `(U, 𝐕)` and `𝐕(z) = e^{ia₀A(z)}U` a holomorphic family, `‖z‖ < r`, whose deviations are defined
and lie in the polydisc of `dw`. If at the real points of the polydisc the deviation is real and `𝐕(z)` is minimal for its
own data with an orbit of small constant, then `U(B(z)) = 𝐕(z)^{W(𝐕(z))}` on the support at every `z` of the polydisc
(`chart_moved_real_of_min` at the real points, through the chart `dw` moved to `𝐕(z)`, and `moved_eq_gaugeW_extend`).
* `chart_family_moved`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

open Classical in
/-- **`U(B) = 𝐕^{W}` along a family covered by one chart** (see the module documentation). -/
theorem chart_family_moved (hGc : IsClosed G.mats) (hComplex : G.carrier ≤ G.complexified)
    {U V : SupportedConfig T Yf N} (dw : SupportChart hG Q P hm Y U V) (hcol : SupportCollar T Yf)
    (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig T Yf N) (α : ℝ), 0 ≤ α → (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField T hG Yf X α → AxialTransportData G T .mean (supportedConfigValue T Yf X))
    (S₀ : SeqDom) {r : ℝ} (hr : 0 < r) (A : (LBond S₀ → Mat) → supportBondSet T Yf → Mat)
    (hA : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → AnalyticAt ℂ A z)
    (hdef : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) →
      SupportDeviationDefined hG Q P hm Y U (supportMove U (A z)))
    (hsmall : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) →
      ‖supportDeviation hG Q P hm Y U (supportMove U (A z))‖ < P.C_d * dw.ε₁ ∧
        ∀ c, supportDeviation hG Q P hm Y U (supportMove U (A z)) c ∈ G.lieC)
    (hD : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → ∀ cb : LBond T,
      AnalyticAt ℂ (fun A'' : supportBondSet T Yf → Mat =>
        ((layerData T (supportedConfigValue T Yf (supportMove U A'')) cb : Matˣ) : Mat)) (A z))
    (hW : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → ∀ x,
      AnalyticAt ℂ (fun A'' : supportBondSet T Yf → Mat =>
        ((blockChainTransport T (supportedConfigValue T Yf (supportMove U A'')) x : Matˣ) : Mat)) (A z))
    (hRealPt : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lie) →
      (∀ c, supportDeviation hG Q P hm Y U (supportMove U (A z)) c ∈ G.lie) ∧ ∃ α : ℝ, 0 ≤ α ∧
        (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG T Yf
          (layerData T (supportedConfigValue T Yf (supportMove U (A z)))) P.aV0 α ∧
        SupportedMinimalField T hG Yf P.aV0 (layerData T (supportedConfigValue T Yf (supportMove U (A z))))
          (supportMove U (A z)))
    (z₀ : LBond S₀ → Mat) (hz₀ : ‖z₀‖ < r) (hz₀l : ∀ c, z₀ c ∈ G.lieC) :
    restrictSupport T Yf (dw.moved (supportDeviation hG Q P hm Y U (supportMove U (A z₀)))) =
      gaugeSupportedConfig T Yf (blockChainTransport T (supportedConfigValue T Yf (supportMove U (A z₀))))
        (supportMove U (A z₀)) := by
  refine moved_eq_gaugeW_extend hGc dw S₀ hr A hA hdef hsmall hD hW (fun z hz hzr => ?_) z₀ hz₀ hz₀l
  have hzl : ∀ c, z c ∈ G.lieC := fun c => GaugeGroup.lie_subset_lieC (hzr c)
  obtain ⟨hBr, α, hα, hαc, hOrb, hVmin⟩ := hRealPt z hz hzr
  exact chart_moved_real_of_min hComplex (dw.reV (hdef z hz hzl) (hsmall z hz hzl).1) hcol hRM hAxC hBr hα hαc
    hOrb hVmin

end RetainedSmallField
end CoreLean

end
