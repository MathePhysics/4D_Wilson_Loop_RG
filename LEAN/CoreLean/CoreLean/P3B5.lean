module

public import CoreLean.P3B4
public import CoreLean.LayerPairStatement

@[expose] public section

/-! # `lem:layer-pair`(i), P3B5: a chart of the configurations of `def:derived-minimiser` exists

For a sequence `Q` with a support `Y` (the wide collar), the constants `P` of `def:derived-minimiser`, a gauge field `U`
and a configuration `V` on the bonds of `Y`: if the data `V₀` of `U` are regular with an admissible `ε₁`, the deviation
is defined with `‖B‖ < C_dε₁`, the data have the minimal orbit of `thm:minimiser` on the support with `B₃ε₁`, the
reblocked sequence has the collar `SupportCollar`, and `L²B₃ε₁` is small, then a chart (`SupportChart`) exists: its
base is the minimal configuration in the axial gauge (`supported_axial_minimal'`), its inner charts those of
`lem:support-moved-minimiser` (`DerivedConstants.uniform`).
* `supportChart_exists`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedAxialRepresentative
  RetainedVariational WalkLocal RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A chart exists** (see the module documentation). -/
theorem supportChart_exists (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cSmall : ℝ, 0 < cSmall ∧ ∀ (Q : SeqDom), hS Q = h → ∀ (P : DerivedConstants hG Q.L) (hm : P.m₁ ≤ Q.mM)
      (Y : Set (Tor (ellT Q.L Q.mT))),
      Q.L * P.R₂ * Q.L ^ P.m₁ ≤ Q.L ^ Q.mM → 27 ≤ Q.R → P.ϱ ≤ ((Q.R * Q.L ^ Q.mM : ℕ) : ℝ) →
      10 * Q.L ^ Q.mM < Q.L ^ Q.mT → RetainedSupportWideCollar Q P.m₁ P.R₂ Y →
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ (U V : SupportedConfig T Yf N) {ε₁ : ℝ}, 0 ≤ ε₁ → P.C_d' * ε₁ ≤ P.aV1' →
        (T.L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ cSmall → 0 ≤ P.B₃ →
        (∀ c, supportData hG Q P hm Y U c ∈ G.carrier) →
        SupportedRegularData T Yf (supportData hG Q P hm Y U) ε₁ →
        SupportDeviationDefined hG Q P hm Y U V → ‖supportDeviation hG Q P hm Y U V‖ < P.C_d * ε₁ →
        RetainedSupportedMinimalOrbitAt hG T Yf (supportData hG Q P hm Y U) P.aV0 (P.B₃ * ε₁) →
        Nonempty (SupportChart hG Q P hm Y U V) := by
  obtain ⟨cSmall, hc, hAx⟩ := supported_axial_minimal' G hG hGc hconn h hh
  refine ⟨cSmall, hc, fun Q hQh P hm Y hMesh hR hϱ hT hW hcol hRMT U V ε₁ hε hadm hcs hB₃ hmem hdata hdef
    hsmall hOrbit => ?_⟩
  obtain ⟨U₀, hMin, -, hax⟩ := hAx (S := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) hQh hcol hRMT (mul_nonneg hB₃ hε) hcs hOrbit
  obtain ⟨hΩ, D, F₀, hmove, -, hcont, -⟩ :=
    P.uniform Q rfl hm hMesh hR hϱ hT Y hW ε₁ hε hadm (supportData hG Q P hm Y U) U₀ hmem hdata hMin
  exact ⟨⟨ε₁, U₀, hΩ, D, F₀, hε, hadm, hmem, hdata, hdef, hsmall, hMin, hax, hmove, hcont⟩⟩

end CoreLean.WalkFamilies

end
