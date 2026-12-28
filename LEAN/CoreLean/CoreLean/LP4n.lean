module

public import CoreLean.LP5b
public import CoreLean.LP4m

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4n: the derived configuration is `𝐔^W`, by real points

Let `dw` be a chart (of `lem:layer-pair`, for any sequence) at `(U, 𝐔)`, and `𝐔(z) = e^{ia₀A(z)}U` a family of
configurations on the support with `A` holomorphic in a parameter `z` (rows of some sequence) on the polydisc
`‖z‖ < r`, with `𝐔(z₀) = 𝐔`. If on the polydisc the deviation `B(z)` of `𝐔(z)` is defined and in the polydisc of `dw`,
and at the real points `U(B(z)) = 𝐔(z)^{W(𝐔(z))}` on the support (`chart_moved_real`), then this holds at `z₀`
(`retained_background_extend_real_lie_identity`), the two sides being holomorphic (LP4m, `chart_moved_analyticAt`).
* `SupportChart.reV`, `moved_eq_gaugeW_extend`. -/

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

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- A chart moved to another configuration with a small deviation (the fields other than the deviation's do not depend
on the configuration). -/
def SupportChart.reV {U V V' : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (hdef : SupportDeviationDefined hG Q P hm Y U V')
    (hsmall : ‖supportDeviation hG Q P hm Y U V'‖ < P.C_d * d.ε₁) : SupportChart hG Q P hm Y U V' :=
  ⟨d.ε₁, d.U₀, d.hΩ, d.D, d.F₀, d.nonneg, d.admissible, d.data_mem, d.data, hdef, hsmall, d.minimal, d.axial,
    d.move, d.continuation⟩

open Classical in
/-- **The extension by real points** (see the module documentation). -/
theorem moved_eq_gaugeW_extend (hGc : IsClosed G.mats) {U V : SupportedConfig T Yf N}
    (dw : SupportChart hG Q P hm Y U V) (S₀ : SeqDom) {r : ℝ} (hr : 0 < r)
    (A : (LBond S₀ → Mat) → supportBondSet T Yf → Mat)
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
    (hReal : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lie) →
      restrictSupport T Yf (dw.moved (supportDeviation hG Q P hm Y U (supportMove U (A z)))) =
        gaugeSupportedConfig T Yf (blockChainTransport T (supportedConfigValue T Yf (supportMove U (A z))))
          (supportMove U (A z)))
    (z₀ : LBond S₀ → Mat) (hz₀ : ‖z₀‖ < r) (hz₀l : ∀ c, z₀ c ∈ G.lieC) :
    restrictSupport T Yf (dw.moved (supportDeviation hG Q P hm Y U (supportMove U (A z₀)))) =
      gaugeSupportedConfig T Yf (blockChainTransport T (supportedConfigValue T Yf (supportMove U (A z₀))))
        (supportMove U (A z₀)) := by
  let F : (LBond S₀ → Mat) → (supportBondSet T Yf → Mat) := fun z b =>
    ((dw.moved (supportDeviation hG Q P hm Y U (supportMove U (A z))) b.val.1 b.val.2 : Matˣ) : Mat)
  let H : (LBond S₀ → Mat) → (supportBondSet T Yf → Mat) := fun z b =>
    ((gaugeSupportedConfig T Yf (blockChainTransport T (supportedConfigValue T Yf (supportMove U (A z))))
      (supportMove U (A z)) b : Matˣ) : Mat)
  have hF : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → AnalyticAt ℂ F z := by
    intro z hz hl
    have hdev := deviation_param_analyticAt U A z (hA z hz hl) (hdef z hz hl) (hD z hz hl)
    rw [analyticAt_pi_iff]
    intro b
    exact (chart_moved_analyticAt dw _ (hsmall z hz hl).1 (hsmall z hz hl).2 b.val.1 b.val.2).comp_of_eq hdev rfl
  have hH : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → AnalyticAt ℂ H z := by
    intro z hz hl
    have hAz := hA z hz hl
    rw [analyticAt_pi_iff]
    intro b
    have hw1 := W_param_analyticAt T Yf U A z hAz (hW z hz hl) b.val.2
    have hw2 := W_param_analyticAt T Yf U A z hAz (hW z hz hl) (b.val.2 + unit _ b.val.1)
    have hInv : AnalyticAt ℂ (fun z' => (((blockChainTransport T (supportedConfigValue T Yf (supportMove U (A z')))
        (b.val.2 + unit _ b.val.1))⁻¹ : Matˣ) : Mat)) z := by
      have hI := analyticAt_inverse (𝕜 := ℂ)
        (blockChainTransport T (supportedConfigValue T Yf (supportMove U (A z))) (b.val.2 + unit _ b.val.1))
      have e : (fun z' => (((blockChainTransport T (supportedConfigValue T Yf (supportMove U (A z')))
          (b.val.2 + unit _ b.val.1))⁻¹ : Matˣ) : Mat)) = fun z' => Ring.inverse
            ((blockChainTransport T (supportedConfigValue T Yf (supportMove U (A z'))) (b.val.2 + unit _ b.val.1) :
              Matˣ) : Mat) := by
        funext z'; rw [Ring.inverse_unit]
      rw [e]
      exact hI.comp_of_eq hw2 rfl
    have hAb : AnalyticAt ℂ (fun z' => A z' b) z := (analyticAt_pi_iff.1 hAz) b
    have hV : AnalyticAt ℂ (fun z' => ((supportMove U (A z') b : Matˣ) : Mat)) z := by
      simp only [supportMove, Units.val_mul, expU_val]
      exact ((NormedSpace.exp_analytic _).comp_of_eq (hAb.fun_const_smul (c := Complex.I * aC T)) rfl).fun_mul
        analyticAt_const
    refine ((hw1.mul hV).mul hInv).congr (Filter.Eventually.of_forall fun z' => ?_)
    simp only [gaugeSupportedConfig, restrictSupport, Config.gauge, Units.val_mul, supportedConfigValue,
      dif_pos b.property, Pi.mul_apply]
  have hFH := retained_background_extend_real_lie_identity (S := S₀) hG hGc hr F H hF hH
    (fun z hz hr' => by
      have h := hReal z hz hr'
      funext b
      exact congrArg (fun v : Matˣ => (v : Mat)) (congrFun h b))
    z₀ hz₀ hz₀l
  funext b
  apply Units.ext
  exact congrFun hFH b

end RetainedSmallField
end CoreLean

end
