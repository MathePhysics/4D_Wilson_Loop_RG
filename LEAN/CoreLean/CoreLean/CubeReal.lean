module

public import CoreLean.CubeIdentity
public import CoreLean.LP4g
public import CoreLean.LP5b

@[expose] public section

/-! # `prop:cube-gauge`, CG6b: the identity `(𝐔₀^u)^ĝ = W` at a real point

Proof of `prop:cube-gauge`, "The transformation": "`𝐔₀^u` is a critical configuration of `𝖲` on `□₀` for the data
`D(𝐔)^u = D(𝐔^u) = e^{iB''}` [...] So is `W`, and by Theorem `thm:minimiser`(ii) on `□₀` there is `g ∈ 𝒢_𝐁` with
`(𝐔₀^u)^g = W`; it is the element of Lemma `lem:axial-representative` for the configuration `𝐔₀^u` and the axial gauge
of `id`, given by `eq:axial-transformation` through the mean transports of `𝐔₀^u`, since `W` is in this gauge."

The cube's chart data with the trivial base, together with the facts of the trivial data (`cube_trivial_facts`), form a
chart of `def:derived-minimiser` at the pair (trivial configuration, `𝐕`) for every configuration `𝐕` on the bonds of
`□₀` whose deviation `B` from the trivial data is defined and smaller than `C_dε` (`CubeChart.toSupportChart`); its
configuration `U(B)` is the configuration `W` of the cube built from `B` (`toSupportChart_moved`). If `B` is real and
`𝐕` is minimal for its own data (with an orbit of that data and the transports of its blocks in the chart of
`lem:axial-representative`), then `U(B) = 𝐕^{W(y, x)}` on the bonds of `□₀`, `W(y, x)` the transports along the chains
of the blocks of `𝐕` (`chart_moved_real`): this is `cube_moved_real`, the identity at a real point with `𝐕 = 𝐔₀^u`.
* `isAxialGauge_oneC`, `supportedConfigValue_cubeOne`, `CubeChart.toSupportChart`, `CubeChart.toSupportChart_moved`, `cube_moved_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The trivial configuration is in the axial gauge. -/
theorem isAxialGauge_oneC (T : SeqDom) :
    IsAxialGauge T (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) := by
  intro p j hj z hz x
  rw [RetainedGauge.averaged_oneC]
  exact RelativeAverage.trans_oneC _ _ _

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
  {k : Fin 4 → Fin (stepQ S n)}

theorem supportedConfigValue_cubeOne :
    supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k) =
      (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) :=
  supportedConfigValue_baseOne _ _

/-- **The cube's chart at a configuration `𝐕`.** -/
def CubeChart.toSupportChart (c : CubeChart Q n hn k)
    (hmem : ∀ c, cubeV0 S Q n hn k c ∈ G.carrier)
    (hdata : SupportedRegularData (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeV0 S Q n hn k) (cubeEps S Q))
    (hmin : SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (cubeV0 S Q n hn k) (cubeOne S Q n hn k))
    (V : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N)
    (hdef : SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V)
    (hsmall : ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V‖ <
      Q.P.C_d * cubeEps S Q) :
    SupportChart hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V :=
  ⟨cubeEps S Q, cubeOne S Q n hn k, c.hΩ, c.D, c.F₀, div_nonneg Q.P.aV1'_pos.le Q.P.C_d'_pos.le,
    by unfold cubeEps; rw [mul_div_cancel₀ _ Q.P.C_d'_pos.ne'], hmem, hdata, hdef, hsmall, hmin,
    by rw [supportedConfigValue_cubeOne]; exact isAxialGauge_oneC _, c.move, c.cont⟩

/-- **The configuration `U(B)` of the cube's chart is `W`.** -/
theorem CubeChart.toSupportChart_moved (c : CubeChart Q n hn k) {hmem hdata hmin V hdef hsmall}
    (q : PairOn (N := N) S (cube0 S n k)) :
    (c.toSupportChart hmem hdata hmin V hdef hsmall).moved (CubeChart.B Q n hn k q) = c.W q := by
  show supportMovedConfig hG _ _ c.hΩ
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
      (cubeV0 S Q n hn k) c.D c.F₀ (CubeChart.B Q n hn k q) = c.W q
  unfold supportMovedConfig CubeChart.W CubeChart.w'' CubeChart.Z CubeChart.h
  rw [supportedConfigValue_cubeOne]
  rfl

/-- **The identity at a real point**: for a configuration `𝐕` on the bonds of `□₀` whose deviation `B` from the
trivial data is defined, real, and smaller than `C_dε`, and which is minimal for its own data, `U(B) = 𝐕^{W(y, x)}`
on the bonds of `□₀`. -/
theorem cube_moved_real (c : CubeChart Q n hn k)
    (hmem : ∀ c, cubeV0 S Q n hn k c ∈ G.carrier)
    (hdata : SupportedRegularData (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeV0 S Q n hn k) (cubeEps S Q))
    (hmin : SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (cubeV0 S Q n hn k) (cubeOne S Q n hn k))
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (V : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N)
    (hdef : SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V)
    (hsmall : ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V‖ <
      Q.P.C_d * cubeEps S Q)
    (hBr : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V c ∈ G.lie)
    {α : ℝ}
    (hOrb : RetainedSupportedMinimalOrbitAt hG (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (layerData (cubeT S Q n hn k)
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V)) Q.P.aV0 α)
    (hVmin : SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (layerData (cubeT S Q n hn k)
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V)) V)
    (hF : AxialTransportData G (cubeT S Q n hn k) .mean
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V)) :
    restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        ((c.toSupportChart hmem hdata hmin V hdef hsmall).moved
          (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V)) =
      gaugeSupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (blockChainTransport (cubeT S Q n hn k)
          (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V)) V :=
  chart_moved_real (c.toSupportChart hmem hdata hmin V hdef hsmall) hcol hRM hBr hOrb hVmin hF

end RetainedSmallField
end CoreLean

end
