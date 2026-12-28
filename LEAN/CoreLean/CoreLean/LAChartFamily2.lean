module

public import CoreLean.P3B28b
public import CoreLean.SS6b
public import CoreLean.LocalUnitsUnits

@[expose] public section

/-! # The transports of one chart along a holomorphic family of forms

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": "the transports `T` (Lemma `lem:domain-pair`(i))
[depend holomorphically on the parameter], at the fixed gauge field `U₀`". `chart_transport_family_analyticAt`: along a
family `t ↦ A'(t)` as in `chart_field_family_analyticAt`, with the deviations small in the sense of
`chart_transport_analyticAt` and the transports `W(y, x)` of the moved configurations holomorphic, the transports
`T = w_B^{−1}W` of the chart are holomorphic in `t` (`chart_transport_analyticAt` at the retargeted chart at `A'(t)`).
* `chart_transport_family_analyticAt`. -/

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
/-- **The transports of one chart along a holomorphic family are holomorphic** (see the module documentation). -/
theorem chart_transport_family_analyticAt (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ r : ℝ, 0 < r ∧ ∀ {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
      {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
      {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
      (d : SupportChart hG Q P hm Y U V),
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      hS T = h → SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ {α : ℝ}, 0 ≤ α → (T.L : ℝ) ^ 2 * α ≤ 2 * r → SupportedRegularField T hG Yf d.U₀ α →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Af : E → supportBondSet T Yf → Mat) {O : Set E},
      (∀ t ∈ O, AnalyticAt ℂ Af t) →
      (∀ t ∈ O, SupportDeviationDefined hG Q P hm Y U (supportMove U (Af t))) →
      (∀ t ∈ O, ‖supportDeviation hG Q P hm Y U (supportMove U (Af t))‖ < P.C_d * d.ε₁) →
      (∀ t ∈ O, ∀ c, supportDeviation hG Q P hm Y U (supportMove U (Af t)) c ∈ G.lieC) →
      (∀ t ∈ O, (T.L : ℝ) * (P.Cmm * ‖supportDeviation hG Q P hm Y U (supportMove U (Af t))‖) ≤ r / 2) →
      (∀ t ∈ O, ∀ cb, AnalyticAt ℂ (fun A'' => ((layerData T (supportedConfigValue _ _ (supportMove U A'')) cb :
        Matˣ) : Mat)) (Af t)) →
      (∀ t ∈ O, ∀ x, AnalyticAt ℂ (fun A'' : supportBondSet T Yf → Mat =>
        ((blockChainTransport T (supportedConfigValue T Yf (supportMove U A'')) x : Matˣ) : Mat)) (Af t)) →
      ∀ t ∈ O, ∀ x, AnalyticAt ℂ (fun t' => ((d.transportAt (supportMove U (Af t')) x : Matˣ) : Mat)) t := by
  obtain ⟨r, hr, hTA⟩ := chart_transport_analyticAt G hGc h hh
  refine ⟨r, hr, ?_⟩
  intro hG Q P hm Y U V d T Yf hTh hcol hRM α hα hαr hreg E _ _ Af O hAf hdef hsm hBlie hsmall hD hW t ht x
  set dt := d.retarget (hdef t ht) (hsm t ht) with hdt
  have hB := chart_deviation_analyticAt dt (Af t) rfl (hD t ht)
  have hT := (hTA dt hTh hcol hRM hα hαr hreg (hBlie t ht) (hsmall t ht) (Af t) rfl hB (hW t ht) x).2.1
  exact AnalyticAt.comp_of_eq (g := fun A'' => ((dt.transportAt (supportMove U A'') x : Matˣ) : Mat)) hT (hAf t ht) rfl

end CoreLean.RetainedSmallField
