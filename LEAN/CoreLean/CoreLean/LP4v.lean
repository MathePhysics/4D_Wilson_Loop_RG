module

public import CoreLean.LP4o
public import CoreLean.LP4r
public import CoreLean.LP4t
public import CoreLean.LP4u

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4v: the derived minimiser of a holomorphic family on `□₀`

For a gauge field `U_b` and a holomorphic family `Z(z) = e^{ia₀H(z)}U_b`, `‖z‖ < r`, with `a_l‖H(z)‖ ≤ c₁` on `□₀`, whose
restrictions to `□₀` are minimal for their own data with orbits of small constant at the real points, the derived
minimiser of `Z(z₀)` is `Z(z₀)^{W}` on the bonds of `□₀` at every `z₀` of the polydisc, with the transports `W` of the
minimal sequence `𝖲_□`: a chart of `𝖲_□` with the constant `ε₁ = 2L²c₀ + 2(K + 1)Lc₁` covers the family
(`cube_dev_facts`, `cube_chart_facts`), `chart_family_moved` gives the identity for it, `derivedMinimiser_eq_chart`
identifies its configuration with the derived minimiser, and the transports of `T_□` at `Z(z₀)|_□` are those of `𝖲_□`
at `Z(z₀)` (`derived_blockChainTransport_eq`, `derived_blockChainTransport_local`).
* `cube_gauge_point`, `cube_family_identity`. -/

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

/-- The configuration `(Z|_X)^{W_{T}(Z|_X)}` of the reblocked sequence at a bond of `X` is `Z^{W_{𝖲_X}(Z)}`. -/
theorem cube_gauge_point {hG : G.LieInput} (S : SeqDom) (P : DerivedConstants hG S.L) (mc n : ℕ) (hn : n ≤ S.k)
    (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT))) (Z : Config N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S X) μ) :
    ((gaugeSupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
        (blockChainTransport (derivedReblock S hG P mc n hn hmc hm X)
          (supportedConfigValue (derivedReblock S hG P mc n hn hmc hm X)
            (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
            (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
              (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z)))
        (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z)) ⟨(μ, x), hx⟩ : Matˣ) =
      (Z.gauge (blockChainTransport (derivedSeq S hG P mc n hn hmc X) Z)) μ x := by
  set F := supportedConfigValue (derivedReblock S hG P mc n hn hmc hm X)
    (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
    (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z) with hF
  have hVV : ∀ ν (z : Site (SequenceAverages.N0 S)), S.ef z ∈ X → S.ef (z + unit _ ν) ∈ X → F ν z = Z ν z :=
    fun ν z h1 h2 => support_config_value_on (derivedReblock S hG P mc n hn hmc hm X) _ Z ν z ⟨h1, h2⟩
  have hT : ∀ y, blockChainTransport (derivedReblock S hG P mc n hn hmc hm X) F y =
      blockChainTransport (derivedSeq S hG P mc n hn hmc X) Z y := fun y =>
    (derived_blockChainTransport_eq S P mc n hn hmc hm X F y).trans
      (derived_blockChainTransport_local S P mc n hn hmc X F Z hVV y)
  have hFx : F μ x = Z μ x := support_config_value_on (derivedReblock S hG P mc n hn hmc hm X) _ Z μ x hx
  show _ = blockChainTransport (derivedSeq S hG P mc n hn hmc X) Z x * Z μ x *
    (blockChainTransport (derivedSeq S hG P mc n hn hmc X) Z (x + unit (SequenceAverages.N0 S) μ))⁻¹
  rw [← hT x, ← hT (x + unit (SequenceAverages.N0 S) μ), ← hFx]
  rfl

open Classical in
/-- **The derived minimiser of a holomorphic family on `□₀`** (see the module documentation). -/
theorem cube_family_identity (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (Qc : Set (Tor (ellT S.L S.mT))), IsScaleCube S (l - 1) Qc →
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    let DQ := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0
    let TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    let Xf := SeqDom.ef TQ ⁻¹' Q0
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    ∀ (S₀ : SeqDom) (r : ℝ), 0 < r → ∀ H : (LBond S₀ → Mat) → Form1 N (SequenceAverages.N0 S),
      (∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → AnalyticAt ℂ H z) →
      (∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → ∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
        H z μ x ∈ G.lieC ∧ sp S.L S.k l * ‖H z μ x‖ ≤ c₁) →
      (∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lie) →
        (∀ μ x, x ∈ bondsOf (fineSet S Q0) μ → H z μ x ∈ G.lie) ∧ ∃ α : ℝ, 0 ≤ α ∧ (S.L : ℝ) ^ 2 * α ≤ c ∧
          SupportedMinimalField TQ hG Xf Q.P.aV0 (layerData TQ (AverageHolo.moveC Ub (aC S • H z)))
            (restrictSupport TQ Xf (AverageHolo.moveC Ub (aC S • H z))) ∧
          RetainedSupportedMinimalOrbitAt hG TQ Xf (layerData TQ (AverageHolo.moveC Ub (aC S • H z))) Q.P.aV0 α) →
      ∀ z₀ : LBond S₀ → Mat, ‖z₀‖ < r → (∀ c, z₀ c ∈ G.lieC) → ∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
        derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 Ub (AverageHolo.moveC Ub (aC S • H z₀)) μ x =
          ((AverageHolo.moveC Ub (aC S • H z₀)).gauge
            (blockChainTransport DQ (AverageHolo.moveC Ub (aC S • H z₀)))) μ x := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cax, hcax, hAxC0⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨cD, K, hcD, hK, hDF⟩ := cube_dev_facts G hG hGc R₀ P₀ hP₀
  obtain ⟨cC, hcC, hCF⟩ := cube_chart_facts G hG hGc hconn R₀ P₀ hP₀ hcax hK
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min (min cD cC) cax, lt_min (lt_min hcD hcC) hcax, ?_⟩
  intro S Q hSL hSame hϱ hM l hl1 hl Qc hQc Q0 DQ TQ Xf Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU S₀ r hr H hH hHb
    hReal z₀ hz₀ hz₀l μ x hx
  have kD : min (min cD cC) cax ≤ cD := (min_le_left _ _).trans (min_le_left _ _)
  have kC : min (min cD cC) cax ≤ cC := (min_le_left _ _).trans (min_le_right _ _)
  have kax : min (min cD cC) cax ≤ cax := min_le_right _ _
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hQc
  have hAxC : ∀ (W : SupportedConfig TQ Xf N) (α : ℝ), 0 ≤ α → ((TQ.L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField TQ hG Xf W α → AxialTransportData G TQ .mean (supportedConfigValue TQ Xf W) :=
    fun W α hα hαc hW => hAxC0 TQ hTh hRM Xf hcol W α hα hαc hW
  set Z : (LBond S₀ → Mat) → Config N (SequenceAverages.N0 S) := fun z => AverageHolo.moveC Ub (aC S • H z)
    with hZdef
  set Ub' : SupportedConfig TQ Xf N := restrictSupport TQ Xf Ub with hUb'
  set A : (LBond S₀ → Mat) → supportBondSet TQ Xf → Mat := fun z b => H z b.val.1 b.val.2 with hAdef
  have hVZ : ∀ z, supportMove Ub' (A z) = restrictSupport TQ Xf (Z z) := fun z => by
    funext b
    show expU ((Complex.I * aC TQ) • H z b.val.1 b.val.2) * Ub b.val.1 b.val.2 =
      expU (Complex.I • (aC S • H z b.val.1 b.val.2)) * Ub b.val.1 b.val.2
    rw [smul_smul]
    rfl
  have hA : ∀ z : LBond S₀ → Mat, ‖z‖ < r → (∀ c, z c ∈ G.lieC) → AnalyticAt ℂ A z := fun z hz hzl => by
    have h1 := hH z hz hzl
    rw [analyticAt_pi_iff]
    intro b
    have h2 := (analyticAt_pi_iff.1 h1) b.val.1
    exact (analyticAt_pi_iff.1 h2) b.val.2
  have hDFz := fun z (hz : ‖z‖ < r) (hzl : ∀ c, z c ∈ G.lieC) =>
    hDF S Q hSL hSame hϱ hM l hl1 hl Qc hQc Ub hUbG c₀ c₁ hc₀ hc₁ (hc₀c.trans kD) (hc₁c.trans kD) hPlU (A z)
      (fun b => (hHb z hz hzl b.val.1 b.val.2 b.property).1) (fun b => (hHb z hz hzl b.val.1 b.val.2 b.property).2)
  obtain ⟨hChart, hMovedOrb⟩ :=
    hCF S Q hSL hSame hϱ hM l hl1 hl Qc hQc Ub hUbG c₀ c₁ hc₀ hc₁ (hc₀c.trans kC) (hc₁c.trans kC) hPlU
  set ε₁ : ℝ := 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) with hε₁
  have hLc₁ : 0 < (S.L : ℝ) * c₁ := mul_pos (by exact_mod_cast S.Lpos) hc₁
  have hKε : K * ((S.L : ℝ) * c₁) < ε₁ := by
    have h0 : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) := by positivity
    have h3 : K * ((S.L : ℝ) * c₁) < 2 * (K + 1) * ((S.L : ℝ) * c₁) := by nlinarith only [hK, hLc₁]
    linarith only [h0, h3]
  have hε₁0 : 0 < ε₁ := lt_of_le_of_lt (mul_nonneg hK hLc₁.le) hKε
  have hεCd : ε₁ ≤ Q.P.C_d * ε₁ := le_mul_of_one_le_left hε₁0.le Q.P.one_le_C_d
  -- the covering chart at `Z(z₀)|_□`
  obtain ⟨hdef₀, hBn₀, hBl₀, -, -, -⟩ := hDFz z₀ hz₀ hz₀l
  rw [hVZ z₀] at hdef₀ hBn₀ hBl₀
  obtain ⟨dw, hdw⟩ := hChart (restrictSupport TQ Xf (Z z₀)) hdef₀ (lt_of_lt_of_le (lt_of_le_of_lt hBn₀ hKε) hεCd)
  -- the identity along the family
  have hR := chart_family_moved (Q := DQ) (Y := Q0) hGc hComplex dw hcol hRM hAxC S₀ hr A hA
    (fun z hz hzl => (hDFz z hz hzl).1)
    (fun z hz hzl => ⟨by rw [hdw]; exact lt_of_lt_of_le (lt_of_le_of_lt (hDFz z hz hzl).2.1 hKε) hεCd,
      (hDFz z hz hzl).2.2.1⟩)
    (fun z hz hzl => (hDFz z hz hzl).2.2.2.1) (fun z hz hzl => (hDFz z hz hzl).2.2.2.2.1)
    (fun z hz hzr => by
      have hzl : ∀ c, z c ∈ G.lieC := fun c => GaugeGroup.lie_subset_lieC (hzr c)
      obtain ⟨hHl, α, hα, hαc, hmin, hOrbZ⟩ := hReal z hz hzr
      have hBr := (hDFz z hz hzl).2.2.2.2.2 (fun b => hHl b.val.1 b.val.2 b.property)
      have hagree : ∀ cb ∈ retainedLayerBonds TQ (TQ.ef '' Xf),
          layerData TQ (Z z) cb = layerData TQ (supportedConfigValue TQ Xf (supportMove Ub' (A z))) cb :=
        fun cb hcb => support_layerData_local TQ hcol hRM (Z z) _ (fun i y hy => by
          rw [hVZ z]; exact (support_config_value_on TQ Xf (Z z) i y hy).symm) cb hcb
      refine ⟨hBr, α, hα, hαc.trans kax, orbit_congr hagree hOrbZ, ?_⟩
      have hm' := (supportedMinimal_congr hagree _).1 hmin
      rw [show restrictSupport TQ Xf (AverageHolo.moveC Ub (aC S • H z)) = supportMove Ub' (A z) from
        (hVZ z).symm] at hm'
      exact hm')
    z₀ hz₀ hz₀l
  rw [hVZ z₀] at hR
  -- the derived minimiser is the configuration of the covering chart
  have hEq := derivedMinimiser_eq_chart hGc hComplex S Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 Ub (Z z₀) hcol hRM hAxC dw
    hε₁0 (by rw [hdw]; exact hεCd) (fun B hB hBr => hMovedOrb B hB.le hBr) (lt_of_le_of_lt hBn₀ hKε) hBl₀ μ x hx
  rw [hEq]
  have hpt := congrArg (fun F => (F ⟨(μ, x), hx⟩ : Matˣ)) hR
  exact hpt.trans (cube_gauge_point S Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 (Z z₀) μ x hx)

end RetainedSmallField
end CoreLean

end
