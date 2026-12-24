module

public import CoreLean.LIIk

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIl: `U_k(β(z)) = U(z)^{k̄}` on the polydisc

Both sides are holomorphic in `z` (`chart_moved_analyticAt`, composed with the linear map `β = devGauge k`; the
conjugation by the fixed `k̄`), and they agree at the real points (`chart_gauge_real`); so they agree on the polydisc
(`retained_background_extend_real_lie_identity`).
* `devGauge_analyticAt`, `chart_gauge_extend`. -/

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
local notation "GLN" => Matˣ

theorem devGauge_analyticAt (T : SeqDom) (k : Site (SequenceAverages.N0 T) → GLN) (z : LBond T → Mat) :
    AnalyticAt ℂ (devGauge T k) z := by
  rw [analyticAt_pi_iff]
  intro c
  have h : AnalyticAt ℂ (fun z' : LBond T → Mat => z' c) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond T => Mat) c).analyticAt z
  exact (analyticAt_const.mul h).mul analyticAt_const

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **`U_k(β(z)) = U(z)^{k̄}` on the support, on the polydisc.** -/
theorem chart_gauge_extend (hGc : IsClosed G.mats) (hComplex : G.carrier ≤ G.complexified)
    {U V U' V' : SupportedConfig T Yf N}
    (d : SupportChart hG Q P hm Y U V) (dk : SupportChart hG Q P hm Y U' V')
    (k : Site (SequenceAverages.N0 T) → GLN) (hk : ∀ x, k x ∈ G.carrier)
    (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig T Yf N) (α : ℝ), 0 ≤ α → (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField T hG Yf X α → AxialTransportData G T .mean (supportedConfigValue T Yf X))
    (hdata : ∀ c ∈ retainedLayerBonds T ((T).ef '' Yf),
      supportData hG Q P hm Y U' c = gaugeLayerData T (supportData hG Q P hm Y U) k c)
    {r : ℝ} (hr : 0 < r) (hrd : r ≤ P.C_d * d.ε₁)
    (hrk : ∀ z : LBond T → Mat, ‖z‖ < r → ‖devGauge T k z‖ < P.C_d * dk.ε₁)
    (hOrbits : ∀ z : LBond T → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lie) → ∃ α α' : ℝ, 0 ≤ α ∧ 0 ≤ α' ∧
      (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧ (((T).L : ℕ) : ℝ) ^ 2 * α' ≤ cax ∧
      RetainedSupportedMinimalOrbitAt hG T Yf (retainedBackgroundMovedData (supportData hG Q P hm Y U) z) P.aV0 α ∧
      RetainedSupportedMinimalOrbitAt hG T Yf
        (retainedBackgroundMovedData (supportData hG Q P hm Y U') (devGauge T k z)) P.aV0 α')
    (z₀ : LBond T → Mat) (hz₀ : ‖z₀‖ < r) (hz₀l : ∀ c, z₀ c ∈ G.lieC) :
    restrictSupport T Yf (dk.moved (devGauge T k z₀)) =
      gaugeSupportedConfig T Yf (blockConst T k) (restrictSupport T Yf (d.moved z₀)) := by
  have hβl : ∀ z : LBond T → Mat, (∀ c, z c ∈ G.lieC) → ∀ c, devGauge T k z c ∈ G.lieC :=
    fun z hz c => GaugeGroup.Ad_mem_lieC hG (hComplex (hk _)) (hz c)
  funext b
  apply Units.ext
  let F : (LBond T → Mat) → Mat := fun z => ((dk.moved (devGauge T k z) b.val.1 b.val.2 : GLN) : Mat)
  let H : (LBond T → Mat) → Mat := fun z =>
    ((blockConst T k b.val.2 : GLN) : Mat) * ((d.moved z b.val.1 b.val.2 : GLN) : Mat) *
      (((blockConst T k (b.val.2 + unit _ b.val.1))⁻¹ : GLN) : Mat)
  have hF : ∀ z : LBond T → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → AnalyticAt ℂ F z := fun z hz hzl =>
    (chart_moved_analyticAt dk _ (hrk z hz) (hβl z hzl) b.val.1 b.val.2).comp_of_eq (devGauge_analyticAt T k z) rfl
  have hH : ∀ z : LBond T → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → AnalyticAt ℂ H z := fun z hz hzl =>
    (analyticAt_const.mul (chart_moved_analyticAt d z (lt_of_lt_of_le hz hrd) hzl b.val.1 b.val.2)).mul
      analyticAt_const
  have hFH := retained_background_extend_real_lie_identity (S := (T)) hG hGc hr F H hF hH
    (fun z hz hzr => by
      obtain ⟨α, α', hα, hα', hαc, hα'c, hO, hOk⟩ := hOrbits z hz hzr
      have h := chart_gauge_real hComplex d dk k hk hcol hRM hAxC hdata z (lt_of_lt_of_le hz hrd) (hrk z hz) hzr
        hα hα' hαc hα'c hO hOk
      have hb := congrArg (fun X : SupportedConfig T Yf N => ((X b : GLN) : Mat)) h
      simp only [F, H]
      refine hb.trans ?_
      simp only [gaugeSupportedConfig, restrictSupport, Config.gauge, Units.val_mul,
        support_config_value_on T Yf (d.moved z) b.val.1 b.val.2 b.property])
    z₀ hz₀ hz₀l
  refine hFH.trans ?_
  simp only [H, gaugeSupportedConfig, restrictSupport, Config.gauge, Units.val_mul,
    support_config_value_on T Yf (d.moved z₀) b.val.1 b.val.2 b.property]

end RetainedSmallField
end CoreLean

end
