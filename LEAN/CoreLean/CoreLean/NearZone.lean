module

public import CoreLean.NearStep8

@[expose] public section

/-! # `prop:near-pairs`, step 9: the derived minimisers on a union of cubes

Condition (iv) of `def:pair-space` asks for the derived configurations on every union `Z` of cubes of `π_{m−1}`, not
only on the supports `□₀ = □^{∼5}` of `lem:layer-pair`(iv). The facts `cube_setting_facts`, `cube_dev_facts`,
`cube_chart_facts` and the identity `cube_family_identity` use of `□₀` only that it is a union of cubes of `π_{l−1}`
(`cube_isCubeUnion`), through `minimal_support_collar`; we state them for such a union.
* `zone_setting_facts`, `zone_dev_facts`, `zone_chart_facts`, `zone_family_identity`. -/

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

theorem zone_setting_facts (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {l : ℕ} (hl1 : 1 ≤ l)
    (hl : l ≤ S.k) {Q0 : Set (Tor (ellT S.L S.mT))} (hQc : IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) Q0) :
    let DQ := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0
    let TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    let Xf := SeqDom.ef TQ ⁻¹' Q0
    SupportCollar TQ Xf ∧ 2 * TQ.L ≤ TQ.R * TQ.L ^ TQ.mM ∧ hS TQ = hS R₀ ∧ hS DQ = hS R₀ ∧ TQ.IsWide Q0 ∧
      2 ≤ TQ.mT ∧ DQ.L * Q.P.R₂ * DQ.L ^ Q.P.m₁ ≤ DQ.L ^ DQ.mM ∧ 27 ≤ DQ.R ∧
      Q.P.ϱ ≤ ((DQ.R * DQ.L ^ DQ.mM : ℕ) : ℝ) ∧ 10 * DQ.L ^ DQ.mM < DQ.L ^ DQ.mT ∧
      RetainedSupportWideCollar DQ Q.P.m₁ Q.P.R₂ Q0 ∧ (∀ i, l < i → DQ.Ω i = ∅) ∧
      ∀ (V : LBond TQ → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ Q.P.aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData TQ Xf V ε → RetainedSupportedMinimalOrbitAt hG TQ Xf V Q.P.aV0 (Q.P.B₃ * ε) := by
  intro DQ TQ Xf
  obtain ⟨-, -, hR₂, -, -, -, hOrb⟩ := hP₀
  obtain ⟨e_m₁, e_R₁, e_R₂, e_aV0, e_aV1, e_B₃, -⟩ := hSame
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  have hR₂5 : 5 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  obtain ⟨hMesh, hϱ27, hmc1, hmcM, hTor, hR₂TQ'⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hX : IsCubeUnion S (gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + (l - 1))) Q0 := by
    rw [← gridSide_eq_mc S (by omega : Q.mc ≤ S.mM)]; exact hQc
  have hWide0 := minimal_support_collar S (m₁ := Q.P.m₁) (by omega : 1 ≤ S.mM - Q.mc + (l - 1))
    (by have := S.mM_le; omega) hl Q.mc_le hX hMesh
  have hcol : SupportCollar TQ Xf := WalkFamilies.supportCollar_of_wide _ Q.m₁_le _ hWide0 hR₂2
  have hRM : 2 * TQ.L ≤ TQ.R * TQ.L ^ TQ.mM :=
    WalkFamilies.reblock_two_L_le _ Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1
  have hempty : ∀ i, l < i → DQ.Ω i = ∅ := fun i hi => minimalSeq_Ω_of_lt hl Q.mc_le hi
  have hWide : RetainedSupportWideCollar DQ Q.P.m₁ Q.P.R₂ Q0 :=
    minimal_support_collar S (m₁ := Q.P.m₁) (by omega : 1 ≤ S.mM - Q.mc + (l - 1)) (by have := S.mM_le; omega)
      hl Q.mc_le hX hMesh
  have hTh : hS TQ = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hThD : hS DQ = hS R₀ := hTh
  have hWideT : TQ.IsWide Q0 := isWide_of_wideCollar DQ hWide hR₂5
  have hmT : 2 ≤ TQ.mT := by change 2 ≤ S.mT; have := S.mM_le; omega
  have hTorQ : 10 * TQ.L ^ TQ.mM < TQ.L ^ TQ.mT := by
    change 10 * S.L ^ Q.P.m₁ < S.L ^ S.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos Q.m₁_le)) hTor
  have hWideTQ : RetainedSupportWideCollar TQ P₀.m₁ P₀.R₂ Q0 := by rw [← e_m₁, ← e_R₂]; exact hWide
  refine ⟨hcol, hRM, hTh, hThD, hWideT, hmT, hMesh, le_rfl, hϱ27, hTor, hWide, hempty,
    fun V ε hε hεa hVmem hVreg => ?_⟩
  have h := hOrb TQ hSL (by rw [← e_m₁]; rfl) (by rw [← e_R₂]; exact hR₂TQ') hTorQ Q0 hWideTQ V ε hε
    (by rw [← e_aV1]; exact hεa) hVmem hVreg
  rw [← e_aV0, ← e_B₃] at h
  exact h

open Classical in
/-- **The deviation, its holomorphy, and the real points on a union `Z` of cubes of `π_{l−1}`** (as `cube_dev_facts`). -/
theorem zone_dev_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (Q0 : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) Q0 →
    let DQ := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0
    let TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    let Xf := SeqDom.ef TQ ⁻¹' Q0
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    let Ub' : SupportedConfig TQ Xf N := restrictSupport TQ Xf Ub
    ∀ A : supportBondSet TQ Xf → Mat, (∀ b, A b ∈ G.lieC) → (∀ b, sp S.L S.k l * ‖A b‖ ≤ c₁) →
      SupportDeviationDefined hG DQ Q.P Q.m₁_le Q0 Ub' (supportMove Ub' A) ∧
      ‖supportDeviation hG DQ Q.P Q.m₁_le Q0 Ub' (supportMove Ub' A)‖ ≤ K * ((S.L : ℝ) * c₁) ∧
      (∀ cb, supportDeviation hG DQ Q.P Q.m₁_le Q0 Ub' (supportMove Ub' A) cb ∈ G.lieC) ∧
      (∀ cb : LBond TQ, AnalyticAt ℂ (fun A'' : supportBondSet TQ Xf → Mat =>
        ((layerData TQ (supportedConfigValue TQ Xf (supportMove Ub' A'')) cb : Matˣ) : Mat)) A) ∧
      (∀ x, AnalyticAt ℂ (fun A'' : supportBondSet TQ Xf → Mat =>
        ((blockChainTransport TQ (supportedConfigValue TQ Xf (supportMove Ub' A'')) x : Matˣ) : Mat)) A) ∧
      ((∀ b, A b ∈ G.lie) → ∀ cb, supportDeviation hG DQ Q.P Q.m₁_le Q0 Ub' (supportMove Ub' A) cb ∈ G.lie) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  obtain ⟨cdev, K, hcdev, hK, hDev⟩ := supportDeviation_bound_lieC G hG hGc h hh
  obtain ⟨cDA, hcDA, hDA⟩ := supported_data_analyticAt G hG hGc h hh
  obtain ⟨cWA, hcWA, hWA⟩ := supported_W_analyticAt G hG hGc h hh
  obtain ⟨creal, hcreal, hDataReal⟩ := supported_data_real G hG hGc h hh
  obtain ⟨rdev, hrdev, hDevLie⟩ := supportDeviation_mem_lie G hGc
  have hK1 : (0 : ℝ) < K + 1 := by linarith only [hK]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := min (min (min cmem cdev) (min cDA cWA)) (min creal
      (min (Real.log 2 / (2 * (K + 1))) (rdev / (K + 1)))) with hcdef
  have hc : 0 < c :=
    lt_min (lt_min (lt_min hcmem hcdev) (lt_min hcDA hcWA)) (lt_min hcreal (lt_min (by positivity) (by positivity)))
  refine ⟨c, K, hc, hK, ?_⟩
  intro S Q hSL hSame hϱ hM l hl1 hl Q0 hQc DQ TQ Xf Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU Ub' A hAl' hAb
  have k2 : c ≤ cmem := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k3 : c ≤ cdev := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k4 : c ≤ cDA := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : c ≤ cWA := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k6 : c ≤ creal := (min_le_right _ _).trans (min_le_left _ _)
  have k7 : c ≤ Real.log 2 / (2 * (K + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k8 : c ≤ rdev / (K + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hcol, hRM, hTh, hThD, -, hmT, -, -, -, -, -, hempty, -⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hQc
  have hFG : LatticeKappa.IsGField G (supportedConfigValue TQ Xf Ub') := by
    intro μ x
    unfold supportedConfigValue
    split_ifs
    · exact hUbG _ _
    · exact G.carrier.one_mem
  have hUbG' : ∀ b, Ub' b ∈ G.carrier := fun b => hUbG b.val.1 b.val.2
  obtain ⟨hPl, hAl⟩ := cube_layer_bounds S Q hl Q0 hempty Ub hc₀ hPlU
  have hAT := hAl A hAb
  have hmem := hMem TQ hTh Xf hcol hRM _ hFG c₀ hc₀ (hc₀c.trans k2) hPl
  have hK1c : K * ((S.L : ℝ) * c₁) ≤ (K + 1) * c :=
    (mul_le_mul_of_nonneg_left hc₁c hK).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc.le)
  have hKlog : K * (((TQ.L : ℕ) : ℝ) * c₁) < Real.log 2 := by
    have h2 := mul_le_mul_of_nonneg_left k7 hK1.le
    have e : (K + 1) * (Real.log 2 / (2 * (K + 1))) = Real.log 2 / 2 := by
      field_simp [hK1.ne']
    rw [e] at h2
    change K * ((S.L : ℝ) * c₁) < Real.log 2
    linarith only [hK1c, h2, hlog]
  obtain ⟨hdef, hBn, hBl⟩ := hDev DQ Q.P Q.m₁_le Q0 hThD hcol hRM hmT Ub' hUbG' A hAl' c₀ c₁ hc₀ hc₁
    (hc₀c.trans k3) (hc₁c.trans k3) hKlog hPl hAT
  have hBn' : ‖supportDeviation hG DQ Q.P Q.m₁_le Q0 Ub' (supportMove Ub' A)‖ ≤ K * ((S.L : ℝ) * c₁) := hBn
  refine ⟨hdef, hBn', hBl,
    hDA TQ hTh hmT Xf hcol hRM Ub' hUbG' A hAl' c₀ c₁ hc₀ hc₁ (hc₀c.trans k4) (hc₁c.trans k4) hPl hAT,
    hWA TQ hTh hmT Xf hcol hRM Ub' hUbG' A hAl' c₀ c₁ hc₀ hc₁ (hc₀c.trans k5) (hc₁c.trans k5) hPl hAT,
    fun hreal => ?_⟩
  have hVG := hDataReal TQ hTh hmT Xf hcol hRM Ub' hUbG' A hAl' c₀ c₁ hc₀ hc₁ (hc₀c.trans k6) (hc₁c.trans k6)
    hPl hAT hreal
  have hBr : ‖supportDeviation hG DQ Q.P Q.m₁_le Q0 Ub' (supportMove Ub' A)‖ ≤ rdev := by
    have h2 := mul_le_mul_of_nonneg_left k8 hK1.le
    rw [mul_div_cancel₀ _ hK1.ne'] at h2
    exact hBn'.trans (hK1c.trans h2)
  exact hDevLie hdef hVG hmem hBr

open Classical in
/-- **The charts of the minimal sequence of `Z` with the constant `ε₁` and the orbits of the moved data** (as `cube_chart_facts`; see the module
documentation), for a given `K ≥ 0`. -/
theorem zone_chart_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {cax : ℝ} (hcax : 0 < cax) {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (Q0 : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) Q0 →
    let DQ := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0
    let TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    let Xf := SeqDom.ef TQ ⁻¹' Q0
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    let Ub' : SupportedConfig TQ Xf N := restrictSupport TQ Xf Ub
    let ε₁ : ℝ := 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁)
    (∀ V : SupportedConfig TQ Xf N, SupportDeviationDefined hG DQ Q.P Q.m₁_le Q0 Ub' V →
      ‖supportDeviation hG DQ Q.P Q.m₁_le Q0 Ub' V‖ < Q.P.C_d * ε₁ →
      ∃ d : SupportChart hG DQ Q.P Q.m₁_le Q0 Ub' V, d.ε₁ = ε₁) ∧
    (∀ B : LBond TQ → Mat, ‖B‖ ≤ ε₁ → (∀ cb, B cb ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
      ((TQ.L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧ RetainedSupportedMinimalOrbitAt hG TQ Xf
        (retainedBackgroundMovedData (supportData hG DQ Q.P Q.m₁_le Q0 Ub') B) Q.P.aV0 α) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  obtain ⟨cSmall, hcSmall, hExists⟩ := supportChart_exists_eps G hG hGc hconn h hh
  obtain ⟨rMD, CMD, hrMD, hCMD, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, haV1, hB₃, -⟩ := hP₀'
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hCMD0 : 0 < CMD := by linarith only [hCMD]
  have hB₃0 : 0 < P₀.B₃ := by linarith only [hB₃]
  set E : ℝ := 2 + 2 * (K + 1) with hEdef
  have hE : 0 < E := by positivity
  set c : ℝ := min (min (min c8 cmem) (min (P₀.aV1' / (P₀.C_d' * E)) (P₀.aV1 / (CMD * E))))
    (min (rMD / E) (min (cSmall / (L ^ 2 * P₀.B₃ * E)) (cax / (L ^ 2 * P₀.B₃ * CMD * E)))) with hcdef
  have hc : 0 < c :=
    lt_min (lt_min (lt_min hc8 hcmem) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨c, hc, ?_⟩
  intro S Q hSL hSame hϱ hM l hl1 hl Q0 hQc DQ TQ Xf Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU Ub' ε₁
  have k1 : c ≤ c8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : c ≤ cmem := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k9 : c ≤ P₀.aV1' / (P₀.C_d' * E) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k10 : c ≤ P₀.aV1 / (CMD * E) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k11 : c ≤ rMD / E := (min_le_right _ _).trans (min_le_left _ _)
  have k12 : c ≤ cSmall / (L ^ 2 * P₀.B₃ * E) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k13 : c ≤ cax / (L ^ 2 * P₀.B₃ * CMD * E) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcol, hRM, hTh, hThD, hWideT, -, hMeshD, h27D, hϱD, hTorD, hWideD, hempty, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hQc
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hTL : ((TQ.L : ℕ) : ℝ) = L := hSLr
  have hFG : LatticeKappa.IsGField G (supportedConfigValue TQ Xf Ub') := by
    intro μ x
    unfold supportedConfigValue
    split_ifs
    · exact hUbG _ _
    · exact G.carrier.one_mem
  obtain ⟨hPl, -⟩ := cube_layer_bounds S Q hl Q0 hempty Ub (c₁ := c₁) hc₀ hPlU
  have hmem := hMem TQ hTh Xf hcol hRM _ hFG c₀ hc₀ (hc₀c.trans k2) hPl
  have hreg2 := hReg TQ hTh Xf hcol hRM _ hFG c₀ hc₀ (hc₀c.trans k1) hPl
  -- the constant `ε₁`
  have hK1 : (0 : ℝ) < K + 1 := by linarith only [hK]
  have hLc₁ : 0 < (S.L : ℝ) * c₁ := by rw [hSLr]; positivity
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hε₁E : ε₁ ≤ E * c := by
    have h1 : 2 * ((S.L : ℝ) ^ 2 * c₀) ≤ 2 * c := by linarith only [hc₀c]
    have h2 : 2 * (K + 1) * ((S.L : ℝ) * c₁) ≤ 2 * (K + 1) * c :=
      mul_le_mul_of_nonneg_left hc₁c (by positivity)
    change 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) ≤ (2 + 2 * (K + 1)) * c
    linarith only [h1, h2]
  have hEc : ∀ {X : ℝ}, 0 < X → c ≤ X / E → ε₁ ≤ X := fun {X} hX hcX => by
    have := mul_le_mul_of_nonneg_left hcX hE.le
    rw [mul_div_cancel₀ _ hE.ne'] at this
    linarith only [this, hε₁E]
  have hεaV1' : Q.P.C_d' * ε₁ ≤ Q.P.aV1' := by
    rw [e_Cd', e_aV1']
    have h9 : c ≤ (P₀.aV1' / P₀.C_d') / E := by rw [div_div]; exact k9
    have := hEc (by positivity) h9
    rw [le_div_iff₀ hCd'] at this
    linarith only [this]
  have hεaV1 : ε₁ ≤ P₀.aV1 / CMD := hEc (by positivity) (by rw [div_div]; exact k10)
  have hεaV1b : ε₁ ≤ Q.P.aV1 := by
    rw [e_aV1]
    exact hεaV1.trans (div_le_self haV1.le (by linarith only [hCMD]))
  have hεrMD : ε₁ ≤ rMD := hEc hrMD k11
  have hεSmall : ((TQ.L : ℕ) : ℝ) ^ 2 * (Q.P.B₃ * ε₁) ≤ cSmall := by
    rw [hTL, e_B₃]
    have := hEc (by positivity : 0 < cSmall / (L ^ 2 * P₀.B₃)) (by rw [div_div]; exact k12)
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have hεax : ((TQ.L : ℕ) : ℝ) ^ 2 * (Q.P.B₃ * (CMD * ε₁)) ≤ cax := by
    rw [hTL, e_B₃]
    have := hEc (by positivity : 0 < cax / (L ^ 2 * P₀.B₃ * CMD)) (by rw [div_div]; exact k13)
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  -- the data of the base
  have hdata : SupportedRegularData TQ Xf (supportData hG DQ Q.P Q.m₁_le Q0 Ub') ε₁ := by
    intro j μ ν x hp hw
    refine (hreg2 j μ ν x hp hw).trans ?_
    have h0 : 0 ≤ 2 * (K + 1) * ((S.L : ℝ) * c₁) := by positivity
    change 2 * ((S.L : ℝ) ^ 2 * c₀) ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁)
    linarith only [h0]
  have hOrb₀ := hOrbC (supportData hG DQ Q.P Q.m₁_le Q0 Ub') ε₁ hε₁0 hεaV1b hmem hdata
  have hB₃Q : 0 ≤ Q.P.B₃ := by rw [e_B₃]; exact hB₃0.le
  refine ⟨fun V hdef hsmall => ?_, fun B hB hBr => ?_⟩
  · exact hExists DQ hThD Q.P Q.m₁_le Q0 hMeshD h27D hϱD hTorD hWideD hcol hRM Ub' V hε₁0 hεaV1' hεSmall hB₃Q
      hmem hdata hdef hsmall hOrb₀
  · obtain ⟨hmemB, hregB⟩ := hMD TQ hSL hRM Q0 hWideT (supportData hG DQ Q.P Q.m₁_le Q0 Ub') ε₁ hε₁0 hεrMD hdata
      hmem B hB hBr
    have hCMDa : CMD * ε₁ ≤ Q.P.aV1 := by
      rw [e_aV1]
      have := mul_le_mul_of_nonneg_left hεaV1 hCMD0.le
      rwa [mul_div_cancel₀ _ hCMD0.ne'] at this
    exact ⟨Q.P.B₃ * (CMD * ε₁), mul_nonneg hB₃Q (mul_nonneg hCMD0.le hε₁0), hεax,
      hOrbC _ (CMD * ε₁) (mul_nonneg hCMD0.le hε₁0) hCMDa hmemB hregB⟩

open Classical in
/-- **The derived minimiser of a holomorphic family on `Z`** (as `cube_family_identity`). -/
theorem zone_family_identity (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (Q0 : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) Q0 →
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
  obtain ⟨cD, K, hcD, hK, hDF⟩ := zone_dev_facts G hG hGc R₀ P₀ hP₀
  obtain ⟨cC, hcC, hCF⟩ := zone_chart_facts G hG hGc hconn R₀ P₀ hP₀ hcax hK
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min (min cD cC) cax, lt_min (lt_min hcD hcC) hcax, ?_⟩
  intro S Q hSL hSame hϱ hM l hl1 hl Q0 hQc DQ TQ Xf Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU S₀ r hr H hH hHb
    hReal z₀ hz₀ hz₀l μ x hx
  have kD : min (min cD cC) cax ≤ cD := (min_le_left _ _).trans (min_le_left _ _)
  have kC : min (min cD cC) cax ≤ cC := (min_le_left _ _).trans (min_le_right _ _)
  have kax : min (min cD cC) cax ≤ cax := min_le_right _ _
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, -⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hQc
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
    hDF S Q hSL hSame hϱ hM l hl1 hl Q0 hQc Ub hUbG c₀ c₁ hc₀ hc₁ (hc₀c.trans kD) (hc₁c.trans kD) hPlU (A z)
      (fun b => (hHb z hz hzl b.val.1 b.val.2 b.property).1) (fun b => (hHb z hz hzl b.val.1 b.val.2 b.property).2)
  obtain ⟨hChart, hMovedOrb⟩ :=
    hCF S Q hSL hSame hϱ hM l hl1 hl Q0 hQc Ub hUbG c₀ c₁ hc₀ hc₁ (hc₀c.trans kC) (hc₁c.trans kC) hPlU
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
