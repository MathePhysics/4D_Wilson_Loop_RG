module

public import CoreLean.P3B28b
public import CoreLean.SS6b
public import CoreLean.LocalUnitsUnits

@[expose] public section

/-! # One chart along a holomorphic family of forms

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": "the form `𝓗(𝔟_B)` of the critical pair, its
current, and the transports `T` (Lemma `lem:domain-pair`(i)) [depend holomorphically on the parameter], at the fixed gauge
field `U₀`". A chart `d` at `(U, 𝐕)` serves every `𝐕' = e^{ia₀A''}U` whose deviation is defined and of norm less than
`C_dε₁` (`SupportChart.retarget`), with the same base `U₀`, data, and maps; so along a family `t ↦ A'(t)`, holomorphic on
an open set `O` on which the deviations are defined, small, `𝔤^c`-valued and have holomorphic layer data, the form
`𝓗(B(A'(t)))` and the critical configuration `e^{ia₀𝓗}U₀` of `d` are holomorphic in `t` (`chart_field_analyticAt` and
`chart_critical_analyticAt` at the retargeted chart at `A'(t)`, `chart_deviation_analyticAt`).
* `chart_field_family_analyticAt`, `chart_critical_family_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

open Classical in
/-- **The form of one chart along a holomorphic family is holomorphic** (see the module documentation). -/
theorem chart_field_family_analyticAt {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Af : E → supportBondSet T Yf → Mat) {O : Set E}
    (hAf : ∀ t ∈ O, AnalyticAt ℂ Af t)
    (hdef : ∀ t ∈ O, SupportDeviationDefined hG Q P hm Y U (supportMove U (Af t)))
    (hsm : ∀ t ∈ O, ‖supportDeviation hG Q P hm Y U (supportMove U (Af t))‖ < P.C_d * d.ε₁)
    (hBlie : ∀ t ∈ O, ∀ c, supportDeviation hG Q P hm Y U (supportMove U (Af t)) c ∈ G.lieC)
    (hD : ∀ t ∈ O, ∀ cb, AnalyticAt ℂ (fun A'' => ((layerData T (supportedConfigValue _ _ (supportMove U A'')) cb :
      Matˣ) : Mat)) (Af t)) :
    ∀ t ∈ O, AnalyticAt ℂ (fun t' => d.fieldAt (supportMove U (Af t'))) t := by
  intro t ht
  set dt := d.retarget (hdef t ht) (hsm t ht) with hdt
  have hB := chart_deviation_analyticAt dt (Af t) rfl (hD t ht)
  have hF := chart_field_analyticAt dt (Af t) rfl (hBlie t ht) hB
  exact AnalyticAt.comp_of_eq (g := fun A'' => dt.fieldAt (supportMove U A'')) hF (hAf t ht) rfl

open Classical in
/-- **The critical configuration of one chart along a holomorphic family is holomorphic** (see the module
documentation). -/
theorem chart_critical_family_analyticAt {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Af : E → supportBondSet T Yf → Mat) {O : Set E}
    (hAf : ∀ t ∈ O, AnalyticAt ℂ Af t)
    (hdef : ∀ t ∈ O, SupportDeviationDefined hG Q P hm Y U (supportMove U (Af t)))
    (hsm : ∀ t ∈ O, ‖supportDeviation hG Q P hm Y U (supportMove U (Af t))‖ < P.C_d * d.ε₁)
    (hBlie : ∀ t ∈ O, ∀ c, supportDeviation hG Q P hm Y U (supportMove U (Af t)) c ∈ G.lieC)
    (hD : ∀ t ∈ O, ∀ cb, AnalyticAt ℂ (fun A'' => ((layerData T (supportedConfigValue _ _ (supportMove U A'')) cb :
      Matˣ) : Mat)) (Af t)) :
    ∀ t ∈ O, ∀ μ x, AnalyticAt ℂ (fun t' => ((d.criticalAt (supportMove U (Af t')) μ x : Matˣ) : Mat)) t := by
  intro t ht μ x
  set dt := d.retarget (hdef t ht) (hsm t ht) with hdt
  have hB := chart_deviation_analyticAt dt (Af t) rfl (hD t ht)
  have hC := chart_critical_analyticAt dt (Af t) rfl (hBlie t ht) hB μ x
  exact AnalyticAt.comp_of_eq (g := fun A'' => ((dt.criticalAt (supportMove U A'') μ x : Matˣ) : Mat)) hC (hAf t ht) rfl

end

end CoreLean.RetainedSmallField
