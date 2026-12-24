module

public import CoreLean.LP5h
public import CoreLean.P3B5

@[expose] public section

/-! # `lem:layer-pair`(v), LP5i: charts with a prescribed `ε₁`; two charts at the same base

* `supportChart_exists_eps`: `supportChart_exists` with the chart's `ε₁` the given number.
* `same_base_moved`: two charts at the same gauge field `U` and configuration `𝐔` have the same configuration `U(B)`
  on the bonds of the support for `‖B‖_∞ < C_d·min(ε₁, ε₁⁺)` with values in `𝔤^c`: at the real points both are the
  minimal configuration for the data `e^{iB}V₀` in the axial gauge (`derived_real_point` with `β = B''`), and both are
  holomorphic on the polydisc (`chart_moved_analyticAt`, `retained_background_extend_real_lie_identity`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`supportChart_exists` with the chart's `ε₁` exposed.** -/
theorem supportChart_exists_eps (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
        ∃ d : SupportChart hG Q P hm Y U V, d.ε₁ = ε₁ := by
  obtain ⟨cSmall, hc, hAx⟩ := WalkFamilies.supported_axial_minimal' G hG hGc hconn h hh
  refine ⟨cSmall, hc, fun Q hQh P hm Y hMesh hR hϱ hT hW hcol hRMT U V ε₁ hε hadm hcs hB₃ hmem hdata hdef
    hsmall hOrbit => ?_⟩
  obtain ⟨U₀, hMin, -, hax⟩ := hAx (S := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) hQh hcol hRMT
    (mul_nonneg hB₃ hε) hcs hOrbit
  obtain ⟨hΩ, D, F₀, hmove, -, hcont, -⟩ :=
    P.uniform Q rfl hm hMesh hR hϱ hT Y hW ε₁ hε hadm (supportData hG Q P hm Y U) U₀ hmem hdata hMin
  exact ⟨⟨ε₁, U₀, hΩ, D, F₀, hε, hadm, hmem, hdata, hdef, hsmall, hMin, hax, hmove, hcont⟩, rfl⟩

variable {G : GaugeGroup N} {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **Two charts at the same base** (see the module documentation). -/
theorem same_base_moved (hGc : IsClosed G.mats) {U V : SupportedConfig T Yf N}
    (d d₂ : SupportChart hG Q P hm Y U V) (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    (hComplex : G.carrier ≤ G.complexified) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig T Yf N) (α : ℝ), 0 ≤ α → (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField T hG Yf X α → AxialTransportData G T .mean (supportedConfigValue T Yf X))
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ P.C_d * d.ε₁) (hr₂ : r ≤ P.C_d * d₂.ε₁)
    (hOrbit : ∀ B : LBond T → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
      (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
      RetainedSupportedMinimalOrbitAt hG T Yf (retainedBackgroundMovedData (supportData hG Q P hm Y U) B) P.aV0 α)
    (B : LBond T → Mat) (hB : ‖B‖ < r) (hBl : ∀ c, B c ∈ G.lieC) :
    restrictSupport T Yf (d.moved B) = restrictSupport T Yf (d₂.moved B) := by
  classical
  let F : (LBond T → Mat) → (supportBondSet T Yf → Mat) := fun B'' b =>
    ((d.moved B'' b.val.1 b.val.2 : Matˣ) : Mat)
  let H : (LBond T → Mat) → (supportBondSet T Yf → Mat) := fun B'' b =>
    ((d₂.moved B'' b.val.1 b.val.2 : Matˣ) : Mat)
  have hFH := retained_background_extend_real_lie_identity (S := T) hG hGc hr F H
    (fun B'' hn hl => by
      rw [analyticAt_pi_iff]
      intro b
      exact chart_moved_analyticAt d B'' (lt_of_lt_of_le hn hr₁) hl b.val.1 b.val.2)
    (fun B'' hn hl => by
      rw [analyticAt_pi_iff]
      intro b
      exact chart_moved_analyticAt d₂ B'' (lt_of_lt_of_le hn hr₂) hl b.val.1 b.val.2)
    (fun B'' hn hreal => by
      obtain ⟨α, hα, hαc, hO⟩ := hOrbit B'' hn hreal
      have h := derived_real_point d₂ d hcol hRM hComplex hAxC B'' B'' hreal (lt_of_lt_of_le hn hr₁) hreal
        (lt_of_lt_of_le hn hr₂) (fun _ _ => rfl) hα hαc hO
      funext b
      exact congrArg (fun v : Matˣ => (v : Mat)) (congrFun h b))
    B hB hBl
  funext b
  apply Units.ext
  exact congrFun hFH b

end RetainedSmallField
end CoreLean

end
