module

public import CoreLean.LP4a
public import CoreLean.LP4q

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4r: the base of the derived charts on `□₀`

For a gauge field `U_b` whose plaquettes in `□₀` are bounded by `c₀(a₀/a_l)²`, with `L²c₀, Lc₁` small, and
`ε₁ = 2L²c₀ + 2(K + 1)Lc₁`, the data of `U_b|_□` are regular with `ε₁` and have an orbit (`cube_setting_facts`), a chart
of `𝖲_□` with the constant `ε₁` exists at every configuration whose deviation is defined and `< C_dε₁`
(`supportChart_exists_eps`), and for every form `A` with values in `𝔤^c` and `a_l‖A‖ ≤ c₁` on `□₀` the deviation of
`e^{ia₀A}U_b|_□` is defined, `≤ KLc₁ < ε₁` and in `𝔤^c` (`supportDeviation_bound_lieC`), the data and the transports
`W` are holomorphic at `A` (`supported_data_analyticAt`, `supported_W_analyticAt`), the data are in `G` and the
deviation in `𝔤` if `A` has values in `𝔤` (`supported_data_real`, `supportDeviation_mem_lie`), and the moved data of
`U_b|_□` at a real `B` with `‖B‖ ≤ ε₁` have orbits with a constant `α`, `L²α ≤ c_ax`
(`retained_background_moved_supported_regular`).
* `cube_layer_bounds`, `cube_dev_facts`, `cube_chart_facts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The bounds of `U_b` and `A` on `□₀` in the form of the layers of `T_□`. -/
theorem cube_layer_bounds {G : GaugeGroup N} {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {l : ℕ}
    (hl : l ≤ S.k) (Q0 : Set (Tor (ellT S.L S.mT)))
    (hempty : ∀ i, l < i → (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0).Ω i = ∅)
    (Ub : Config N (SequenceAverages.N0 S)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
      hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) :
    let TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    let Xf := SeqDom.ef TQ ⁻¹' Q0
    (∀ i μ ν x, μ ≠ ν → PlaqIn (TQ.ef ⁻¹' TQ.Ω i ∩ Xf) μ ν x →
      hs ((plaq (supportedConfigValue TQ Xf (restrictSupport TQ Xf Ub)) μ ν x : Mat) - 1) ≤
        c₀ * (a0 TQ / sp TQ.L TQ.k i) ^ 2) ∧
    ∀ A : supportBondSet TQ Xf → Mat, (∀ b, sp S.L S.k l * ‖A b‖ ≤ c₁) →
      ∀ i (b : supportBondSet TQ Xf), b.val ∈ supportBondSet TQ (TQ.ef ⁻¹' TQ.Ω i ∩ Xf) →
        sp TQ.L TQ.k i * ‖A b‖ ≤ c₁ := by
  intro TQ Xf
  have hspmono : ∀ i, i ≤ l → sp S.L S.k i ≤ sp S.L S.k l := fun i hi => by
    unfold Lattices.sp
    have := Lattices.sp_pos (k := S.k) S.Lpos 0
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hi)
      (by simpa [Lattices.sp] using this.le)
  refine ⟨fun i μ ν x hμν hP => ?_, fun A hA i b hb => ?_⟩
  · by_cases hi : i ≤ l
    · have hPX : PlaqIn (fineSet S Q0) μ ν x := ⟨hP.1.2, hP.2.1.2, hP.2.2.1.2, hP.2.2.2.2⟩
      have e : plaq (supportedConfigValue TQ Xf (restrictSupport TQ Xf Ub)) μ ν x = plaq Ub μ ν x :=
        plaq_restrict_eq S Q0 Ub hPX
      rw [e]
      exact (hPl μ ν x hμν hPX).trans (sq_ratio_mono S (l := i) hc₀ (hspmono i hi))
    · exfalso
      have h0 := hP.1.1
      rw [mem_preimage, show TQ.Ω i = ∅ from hempty i (by omega)] at h0
      exact h0
  · by_cases hi : i ≤ l
    · exact (mul_le_mul_of_nonneg_right (hspmono i hi) (norm_nonneg _)).trans (hA b)
    · exfalso
      have h0 := hb.1.1
      rw [mem_preimage, show TQ.Ω i = ∅ from hempty i (by omega)] at h0
      exact h0

open Classical in
/-- **The deviation on `□₀`, its holomorphy, and the real points** (see the module documentation). -/
theorem cube_dev_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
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
  intro S Q hSL hSame hϱ hM l hl1 hl Qc hQc Q0 DQ TQ Xf Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU Ub' A hAl' hAb
  have k2 : c ≤ cmem := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k3 : c ≤ cdev := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k4 : c ≤ cDA := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : c ≤ cWA := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k6 : c ≤ creal := (min_le_right _ _).trans (min_le_left _ _)
  have k7 : c ≤ Real.log 2 / (2 * (K + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k8 : c ≤ rdev / (K + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hcol, hRM, hTh, hThD, -, hmT, -, -, -, -, -, hempty, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hQc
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
/-- **The charts of `𝖲_□` with the constant `ε₁` and the orbits of the moved data** (see the module
documentation), for a given `K ≥ 0`. -/
theorem cube_chart_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {cax : ℝ} (hcax : 0 < cax) {K : ℝ} (hK : 0 ≤ K) :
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
  intro S Q hSL hSame hϱ hM l hl1 hl Qc hQc Q0 DQ TQ Xf Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU Ub' ε₁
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
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hQc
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

end RetainedSmallField
end CoreLean

end
