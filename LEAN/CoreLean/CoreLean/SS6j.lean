module

public import CoreLean.LP4v
public import CoreLean.SS6b
public import CoreLean.SS6d
public import CoreLean.SS6i

@[expose] public section

/-! # `prop:space-stability`(ii), SS6j: one chart for the disc on `Z`

Proof of (ii), "The data": "So the deviation `B_τ` of the data of `𝐔_τ` from `V₀` [...] is defined, holomorphic in
`τ`, and `‖B_τ‖_∞ ≤ 2C'₃α₁ ≤ ½ε₁ ≤ C_dε₁` [...] `U_{m,Z}(𝐔_τ; U) = (e^{ia₀𝓗_τ}U₀)^{w_τ}` [...] holomorphic in `τ` on
the disc `|τ| < R`." For a gauge field `U_b` with plaquettes at most `c₀(a₀/a_m)²` on `Z` (a union of cubes of a grid
`π^{M_c}_{j'}`) and a family `τ ↦ H_τ` of forms, holomorphic on the disc `|τ| < R`, with `a_m‖H_τ‖ ≤ c₁` on the bonds of
`Z`, the deviations `B_τ` of `e^{ia₀H_τ}U_b|_Z` are defined, in `𝔤^c`, with `‖B_τ‖ ≤ KLc₁` (`union_dev_facts`); one
chart `d` of the minimal sequence of `Z` at `U_b|_Z`, with `ε₁ = 2L²c₀ + 2(K + 1)Lc₁` (`union_chart_facts`), covers the
disc; `τ ↦ U(B_τ)` is holomorphic (`moved_param_analyticAt`); and on the bonds of `Z` the derived minimiser of
`e^{ia₀H_τ}U_b` is `U(B_τ)` (`derivedMinimiser_one_chart`, with the axial charts `retained_support_axial_chart`). This
is LP4v (`cube_family_identity`) for the union `Z`, with the configuration of one chart in place of the transports.
* `union_disc_chart`. -/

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

open Classical in
/-- **One chart for a holomorphic disc of configurations on `Z`** (see the module documentation). -/
theorem union_disc_chart (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ) (hl : l ≤ S.k) (j' : ℕ), 1 ≤ j' → Q.mc + j' ≤ S.mT + S.k → ∀ (Z : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ Q.mc) j') Z →
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    ∀ (R : ℝ), 0 < R → ∀ H : ℂ → Form1 N (SequenceAverages.N0 S),
      (∀ τ : ℂ, ‖τ‖ < R → AnalyticAt ℂ H τ) →
      (∀ τ : ℂ, ‖τ‖ < R → ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        H τ μ x ∈ G.lieC ∧ sp S.L S.k l * ‖H τ μ x‖ ≤ c₁) →
    ∃ d : SupportChart hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H 0))),
      d.ε₁ = 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) ∧
      ∀ τ : ℂ, ‖τ‖ < R →
        ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
          (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
          (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
            (AverageHolo.moveC Ub (aC S • H τ)))‖ ≤ K * ((S.L : ℝ) * c₁) ∧
        (∀ cb, supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
          (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
          (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
            (AverageHolo.moveC Ub (aC S • H τ))) cb ∈ G.lieC) ∧
        (∀ μ x, AnalyticAt ℂ (fun τ' : ℂ => (d.moved (supportDeviation hG
          (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
          (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
          (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
            (AverageHolo.moveC Ub (aC S • H τ')))) μ x : Mat)) τ) ∧
        ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
          derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H τ)) μ x =
            d.moved (supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
              (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
                (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
              (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
                (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
                (AverageHolo.moveC Ub (aC S • H τ)))) μ x := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cax, hcax, hAxC0⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨cD, K, hcD, hK, hDF⟩ := union_dev_facts G hG hGc R₀ P₀ hP₀
  obtain ⟨cC, hcC, hCF⟩ := union_chart_facts G hG hGc hconn R₀ P₀ hP₀ hcax hK
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min cD cC, K, lt_min hcD hcC, hK, ?_⟩
  intro S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU R hR H hH hHb
  have kD : min cD cC ≤ cD := min_le_left _ _
  have kC : min cD cC ≤ cC := min_le_right _ _
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, -⟩ :=
    union_setting_facts hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl hj' hj'k hZ
  have hAxC : ∀ (W : SupportedConfig (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) N) (α : ℝ), 0 ≤ α →
      (((derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) hG
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) W α →
      AxialTransportData G (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) .mean
        (supportedConfigValue (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) W) :=
    fun W α hα hαc hW => hAxC0 _ hTh hRM _ hcol W α hα hαc hW
  -- the forms on the bonds of the support
  have hVZ : ∀ τ : ℂ, supportMove (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
      (fun b => H τ b.val.1 b.val.2) =
      restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
        (AverageHolo.moveC Ub (aC S • H τ)) := fun τ => by
    funext b
    show expU ((Complex.I * aC (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)) • H τ b.val.1 b.val.2) *
      Ub b.val.1 b.val.2 = expU (Complex.I • (aC S • H τ b.val.1 b.val.2)) * Ub b.val.1 b.val.2
    rw [smul_smul]
    rfl
  have hA : ∀ τ : ℂ, ‖τ‖ < R → AnalyticAt ℂ (fun τ' : ℂ =>
      (fun b : supportBondSet (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) => H τ' b.val.1 b.val.2)) τ :=
    fun τ hτ => by
      have h1 := hH τ hτ
      rw [analyticAt_pi_iff]
      intro b
      have h2 := (analyticAt_pi_iff.1 h1) b.val.1
      exact (analyticAt_pi_iff.1 h2) b.val.2
  have hDFτ := fun τ (hτ : ‖τ‖ < R) =>
    hDF S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUbG c₀ c₁ hc₀ hc₁ (hc₀c.trans kD) (hc₁c.trans kD) hPlU
      (fun b => H τ b.val.1 b.val.2) (fun b => (hHb τ hτ b.val.1 b.val.2 b.property).1)
      (fun b => (hHb τ hτ b.val.1 b.val.2 b.property).2)
  obtain ⟨hChart, hMovedOrb⟩ :=
    hCF S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUbG c₀ c₁ hc₀ hc₁ (hc₀c.trans kC) (hc₁c.trans kC) hPlU
  have hLc₁ : 0 < (S.L : ℝ) * c₁ := mul_pos (by exact_mod_cast S.Lpos) hc₁
  have hKε : K * ((S.L : ℝ) * c₁) < 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) := by
    have h0 : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) := by positivity
    have h3 : K * ((S.L : ℝ) * c₁) < 2 * (K + 1) * ((S.L : ℝ) * c₁) := by nlinarith only [hK, hLc₁]
    linarith only [h0, h3]
  have hε₁0 : 0 < 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) :=
    lt_of_le_of_lt (mul_nonneg hK hLc₁.le) hKε
  have hεCd : 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) ≤
      Q.P.C_d * (2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁)) :=
    le_mul_of_one_le_left hε₁0.le Q.P.one_le_C_d
  -- the covering chart at `τ = 0`
  have h0R : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; exact hR
  obtain ⟨hdef₀, hBn₀, -, -, -, -⟩ := hDFτ 0 h0R
  rw [hVZ 0] at hdef₀ hBn₀
  obtain ⟨d, hd⟩ := hChart _ hdef₀ (lt_of_lt_of_le (lt_of_le_of_lt hBn₀ hKε) hεCd)
  refine ⟨d, hd, fun τ hτ => ?_⟩
  obtain ⟨hdef, hBn, hBl, hDA, -, -⟩ := hDFτ τ hτ
  have hsmall : ∀ τ' : ℂ, ‖τ'‖ < R →
      ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (supportMove (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
          (fun b => H τ' b.val.1 b.val.2))‖ < Q.P.C_d * d.ε₁ := fun τ' hτ' => by
    rw [hd]
    exact lt_of_lt_of_le (lt_of_le_of_lt (hDFτ τ' hτ').2.1 hKε) hεCd
  have hMoved := moved_param_analyticAt (Q := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) (P := Q.P) (hm := Q.m₁_le)
    (Y := Z) d (fun τ' : ℂ => (fun b => H τ' b.val.1 b.val.2)) τ (hA τ hτ) hdef hDA (hsmall τ hτ) hBl
  rw [hVZ τ] at hdef hBn hBl
  refine ⟨hBn, hBl, fun μ x => ?_, fun μ x hx => ?_⟩
  · have e : (fun τ' : ℂ => (d.moved (supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H τ')))) μ x : Mat)) =
        (fun τ' : ℂ => (d.moved (supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
          (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
          (supportMove (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
            (fun b => H τ' b.val.1 b.val.2))) μ x : Mat)) := by
      funext τ'; rw [hVZ τ']
    rw [e]
    exact hMoved μ x
  · exact derivedMinimiser_one_chart hGc hComplex S Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub
      (AverageHolo.moveC Ub (aC S • H 0)) (AverageHolo.moveC Ub (aC S • H τ)) hcol hRM hAxC d hε₁0
      (by rw [hd]; exact hεCd) (fun B hB hBr => hMovedOrb B hB.le hBr) hdef (lt_of_le_of_lt hBn hKε) hBl μ x hx

end RetainedSmallField
end CoreLean

end
