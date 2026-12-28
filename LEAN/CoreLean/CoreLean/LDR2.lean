module

public import CoreLean.LP5k
public import CoreLean.LP5n
public import CoreLean.LDR1

@[expose] public section

/-! # `lem:derived-real-part`, LDR2: the statement on a sequence with the support `Y`

**`lem:derived-real-part`** for a sequence `Q` with the support `Y` (the core's "determining set of any sequence of domains
with the support `X`"), regarded with the block size `M₁` as in `lem:support-moved-minimiser`: for gauge fields `U`, `U'`
on the bonds of `Y` whose data are regular with one constant `ε₁` in the range of the theorem, a configuration `𝐔`
whose deviations `B`, `B'` from the two data are defined, with values in `𝔤^c`, `‖B‖_∞, ‖B'‖_∞ ≤ ρ`, `16ρ ≤ C_dε₁`, and
`ρ` below a number `c_ρ` of `G` (the role of `r_G`, `1/4`), every chart of `def:derived-minimiser` at `U` and every one
at `U'` give the same configuration on the bonds of `Y`: `U(B) = U'(B')`.

Proof: the wide charts at `U` and `U'` with the constant `ε₁` (`supportChart_exists_eps`), the orbits of the moved data
(`DerivedConstants.Good` with `retained_background_moved_supported_regular`), and `v_compare_Cd` (LDR1). The range of
`ε₁`: `C·C_dε₁ ≤ min(a^v₁, r)` and `L²B₃C·C_dε₁ ≤ c`, with numbers `c, r > 0`, `C ≥ 1` of `L` and `G`.
* `derived_real_part_at`, `derived_real_part`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Fixed

variable {G : GaugeGroup N} {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- `lem:derived-real-part` at a sequence, with the constants of the lemmata used. -/
theorem derived_real_part_at (hGc : IsClosed G.mats) (hComplex : G.carrier ≤ G.complexified) {h : ℕ}
    (hQh : hS Q = h) (hP : P.Good) {cSmall cax rMD CMD cR cψ : ℝ}
    (hChart : ∀ (Q : SeqDom), hS Q = h → ∀ (P : DerivedConstants hG Q.L) (hm : P.m₁ ≤ Q.mM)
      (Y : Set (Tor (ellT Q.L Q.mT))),
      Q.L * P.R₂ * Q.L ^ P.m₁ ≤ Q.L ^ Q.mM → 27 ≤ Q.R → P.ϱ ≤ ((Q.R * Q.L ^ Q.mM : ℕ) : ℝ) →
      10 * Q.L ^ Q.mM < Q.L ^ Q.mT → RetainedSupportWideCollar Q P.m₁ P.R₂ Y →
      let T₁ := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf₁ := SeqDom.ef T₁ ⁻¹' Y
      SupportCollar T₁ Yf₁ → 2 * T₁.L ≤ T₁.R * T₁.L ^ T₁.mM →
      ∀ (U V : SupportedConfig T₁ Yf₁ N) {ε₁ : ℝ}, 0 ≤ ε₁ → P.C_d' * ε₁ ≤ P.aV1' →
        (T₁.L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ cSmall → 0 ≤ P.B₃ →
        (∀ c, supportData hG Q P hm Y U c ∈ G.carrier) →
        SupportedRegularData T₁ Yf₁ (supportData hG Q P hm Y U) ε₁ →
        SupportDeviationDefined hG Q P hm Y U V → ‖supportDeviation hG Q P hm Y U V‖ < P.C_d * ε₁ →
        RetainedSupportedMinimalOrbitAt hG T₁ Yf₁ (supportData hG Q P hm Y U) P.aV0 (P.B₃ * ε₁) →
        ∃ d : SupportChart hG Q P hm Y U V, d.ε₁ = ε₁)
    (hAxC : ∀ S : SeqDom, hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W → ∀ (U : SupportedConfig S W N) (α : ℝ),
      0 ≤ α → (S.L : ℝ)^2 * α ≤ cax → SupportedRegularField S hG W U α →
      AxialTransportData G S .mean (supportedConfigValue S W U))
    (hCMD : 1 ≤ CMD)
    (hMD : ∀ (S : SeqDom), S.L = 2 * h + 1 → 2*S.L ≤ S.R*S.L^S.mM →
      ∀ (W : Set (Tor (ellT S.L S.mT))), S.IsWide W →
      ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ rMD →
        SupportedRegularData S (S.ef ⁻¹' W) V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      ∀ (B : LBond S → Mat), ‖B‖ ≤ ε → (∀ c, B c ∈ G.lie) →
        (∀ c, retainedBackgroundMovedData V₀ B c ∈ G.carrier) ∧
        SupportedRegularData S (S.ef ⁻¹' W) (retainedBackgroundMovedData V₀ B) (CMD*ε))
    (hcR64 : cR ≤ 1 / 64)
    (hcR : ∀ (V₀ V₀' : Matˣ) (W B B' : Mat) (ρ : ℝ),
      V₀ ∈ G.carrier → V₀' ∈ G.carrier → exp (Complex.I • B) * (V₀ : Mat) = W →
      exp (Complex.I • B') * (V₀' : Mat) = W → ‖B‖ ≤ ρ → ‖B'‖ ≤ ρ → ρ ≤ cR →
      exp (Complex.I • psi (-B') B) = ((V₀' * V₀⁻¹ : Matˣ) : Mat) ∧ ‖psi (-B') B‖ ≤ 3 * ρ ∧
        psi (-B') B ∈ G.lie)
    (hψ : ∀ Y Z : Mat, Y ∈ G.lie → Z ∈ G.lie → ‖Y‖ ≤ cψ → ‖Z‖ ≤ cψ → psi Y (-Z) ∈ G.lie)
    (hMesh : Q.L * P.R₂ * Q.L ^ P.m₁ ≤ Q.L ^ Q.mM) (h27 : 27 ≤ Q.R) (hϱ : P.ϱ ≤ ((Q.R * Q.L ^ Q.mM : ℕ) : ℝ))
    (hTor : 10 * Q.L ^ Q.mM < Q.L ^ Q.mT) (hWide : RetainedSupportWideCollar Q P.m₁ P.R₂ Y)
    (U U' V : SupportedConfig T Yf N) {ε₁ ρ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hadm : P.C_d' * ε₁ ≤ P.aV1') (hCa : CMD * (P.C_d * ε₁) ≤ min P.aV1 rMD)
    (hcs : (Q.L : ℝ) ^ 2 * (P.B₃ * (CMD * (P.C_d * ε₁))) ≤ min cSmall cax)
    (hmem : ∀ c, supportData hG Q P hm Y U c ∈ G.carrier) (hmem' : ∀ c, supportData hG Q P hm Y U' c ∈ G.carrier)
    (hdata : SupportedRegularData T Yf (supportData hG Q P hm Y U) ε₁)
    (hdata' : SupportedRegularData T Yf (supportData hG Q P hm Y U') ε₁)
    (hdef : SupportDeviationDefined hG Q P hm Y U V) (hdef' : SupportDeviationDefined hG Q P hm Y U' V)
    (hBl : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC)
    (hB'l : ∀ c, supportDeviation hG Q P hm Y U' V c ∈ G.lieC)
    (hρ0 : 0 < ρ) (hρc : ρ ≤ min cR (cψ / 3)) (hρ16 : 16 * ρ ≤ P.C_d * ε₁)
    (hB : ‖supportDeviation hG Q P hm Y U V‖ ≤ ρ) (hB' : ‖supportDeviation hG Q P hm Y U' V‖ ≤ ρ)
    (d : SupportChart hG Q P hm Y U V) (d' : SupportChart hG Q P hm Y U' V) :
    restrictSupport T Yf (d'.moved (supportDeviation hG Q P hm Y U' V)) =
      restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V)) := by
  classical
  obtain ⟨hm₂, -, hR₂, haV0, haV1, hB₃, hOrb⟩ := hP
  have hQL : Q.L = 2 * h + 1 := by rw [← hQh]; exact SequenceAverages.L_eq Q
  have hLpos : 0 < Q.L := Q.Lpos
  have hR₂2 : 2 ≤ P.R₂ := by have := Q.three_le_L; nlinarith
  have hR₂5 : 5 ≤ P.R₂ := by have := Q.three_le_L; nlinarith
  have hcol : SupportCollar T Yf := WalkFamilies.supportCollar_of_wide Q hm _ hWide hR₂2
  have hTRM : (T).R * (T).L ^ (T).mM = Q.R * Q.L ^ Q.mM := by
    show Q.R * Q.L ^ (Q.mM - P.m₁) * Q.L ^ P.m₁ = Q.R * Q.L ^ Q.mM
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  have hLM : Q.L ≤ Q.L ^ Q.mM := by
    have h1 : Q.L ≤ Q.L * P.R₂ * Q.L ^ P.m₁ := by
      have : 1 ≤ P.R₂ * Q.L ^ P.m₁ := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc Q.L = Q.L * 1 := (mul_one _).symm
        _ ≤ Q.L * (P.R₂ * Q.L ^ P.m₁) := Nat.mul_le_mul_left _ this
        _ = Q.L * P.R₂ * Q.L ^ P.m₁ := by ring
    omega
  have hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM := by
    rw [hTRM]; show 2 * Q.L ≤ _
    have := Nat.mul_le_mul h27 hLM
    omega
  have hRT : P.R₂ ≤ (T).R := by
    show P.R₂ ≤ Q.R * Q.L ^ (Q.mM - P.m₁)
    have e : Q.L ^ Q.mM = Q.L ^ (Q.mM - P.m₁) * Q.L ^ P.m₁ := by rw [← pow_add, Nat.sub_add_cancel hm]
    have h1 : Q.L * P.R₂ * Q.L ^ P.m₁ ≤ Q.L ^ (Q.mM - P.m₁) * Q.L ^ P.m₁ := e ▸ hMesh
    have h2 : Q.L * P.R₂ ≤ Q.L ^ (Q.mM - P.m₁) := Nat.le_of_mul_le_mul_right h1 (pow_pos hLpos _)
    have h3 : P.R₂ ≤ Q.L * P.R₂ := Nat.le_mul_of_pos_left _ hLpos
    have h4 : Q.L ^ (Q.mM - P.m₁) ≤ Q.R * Q.L ^ (Q.mM - P.m₁) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hTor' : 10 * (T).L ^ (T).mM < (T).L ^ (T).mT := by
    show 10 * Q.L ^ P.m₁ < Q.L ^ Q.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hLpos hm)) hTor
  have hTh : hS (T) = h := hQh
  have hWideT : (T).IsWide Y := isWide_of_wideCollar Q hWide hR₂5
  -- the range of `ε₁`
  have hCd := P.one_le_C_d
  have hCdε : ε₁ ≤ P.C_d * ε₁ := le_mul_of_one_le_left hε₁ hCd
  have hCCd : P.C_d * ε₁ ≤ CMD * (P.C_d * ε₁) := le_mul_of_one_le_left (by positivity) hCMD
  have hCMDa : CMD * (P.C_d * ε₁) ≤ P.aV1 := hCa.trans (min_le_left _ _)
  have hεaV1 : ε₁ ≤ P.aV1 := hCdε.trans (hCCd.trans hCMDa)
  have hεr : P.C_d * ε₁ ≤ rMD := hCCd.trans (hCa.trans (min_le_right _ _))
  have hTL : (((T).L : ℕ) : ℝ) = Q.L := rfl
  have hB₃0 : 0 ≤ P.B₃ := by linarith
  have hcsm : ((T).L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ cSmall := by
    rw [hTL]
    have h1 : (Q.L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ (Q.L : ℝ) ^ 2 * (P.B₃ * (CMD * (P.C_d * ε₁))) := by
      gcongr; exact hCdε.trans hCCd
    linarith [min_le_left cSmall cax]
  have hcaxε : (((T).L : ℕ) : ℝ) ^ 2 * (P.B₃ * (CMD * (P.C_d * ε₁))) ≤ cax := by
    rw [hTL]; linarith [min_le_right cSmall cax]
  -- the orbits of the data
  have hOrbC := hOrb (T) rfl rfl hRT hTor' Y hWide
  have hOrbU := hOrbC (supportData hG Q P hm Y U) ε₁ hε₁ hεaV1 hmem hdata
  have hOrbU' := hOrbC (supportData hG Q P hm Y U') ε₁ hε₁ hεaV1 hmem' hdata'
  -- the wide charts
  have hsmall : ‖supportDeviation hG Q P hm Y U V‖ < P.C_d * ε₁ := by linarith
  have hsmall' : ‖supportDeviation hG Q P hm Y U' V‖ < P.C_d * ε₁ := by linarith
  obtain ⟨dw, hdw⟩ := hChart Q hQh P hm Y hMesh h27 hϱ hTor hWide hcol hRM U V hε₁ hadm hcsm hB₃0 hmem hdata hdef
    hsmall hOrbU
  obtain ⟨dw', hdw'⟩ := hChart Q hQh P hm Y hMesh h27 hϱ hTor hWide hcol hRM U' V hε₁ hadm hcsm hB₃0 hmem'
    hdata' hdef' hsmall' hOrbU'
  -- the orbits of the moved data
  have hmoved : ∀ (W₀ : SupportedConfig T Yf N), (∀ c, supportData hG Q P hm Y W₀ c ∈ G.carrier) →
      SupportedRegularData T Yf (supportData hG Q P hm Y W₀) ε₁ →
      ∀ B : LBond T → Mat, ‖B‖ ≤ P.C_d * ε₁ → (∀ c, B c ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
        (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG T Yf (retainedBackgroundMovedData (supportData hG Q P hm Y W₀) B)
          P.aV0 α := by
    intro W₀ hW₀m hW₀d B hBn hBr
    have hdataC : SupportedRegularData T Yf (supportData hG Q P hm Y W₀) (P.C_d * ε₁) :=
      fun j μ ν x hp hc => (hW₀d j μ ν x hp hc).trans hCdε
    obtain ⟨hmv, hreg⟩ := hMD (T) hQL hRM Y hWideT (supportData hG Q P hm Y W₀) (P.C_d * ε₁) (by positivity) hεr
      hdataC hW₀m B hBn hBr
    exact ⟨P.B₃ * (CMD * (P.C_d * ε₁)), by positivity, hcaxε,
      hOrbC _ (CMD * (P.C_d * ε₁)) (by positivity) hCMDa hmv hreg⟩
  have hρ64 : ρ ≤ 1 / 64 := (hρc.trans (min_le_left _ _)).trans hcR64
  exact v_compare_Cd hGc d dw d' dw' hcol hRM hComplex
    (fun X α hα hαc hX => hAxC (T) hTh hRM Yf hcol X α hα hαc hX) hcR
    (fun L _ _ _ hρ' hR hRl hB hBl' => derivedBeta_lie_of hG hψ L hρ' hR hRl hB hBl') hdw hdw' hρ0 hρ16 hρ64
    (hρc.trans (min_le_left _ _)) (hρc.trans (min_le_right _ _)) hB hB' hBl hB'l
    (hmoved U hmem hdata) (hmoved U' hmem' hdata')

end Fixed

/-- **`lem:derived-real-part`.** -/
theorem derived_real_part (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r cρ : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧ 0 < cρ ∧
    ∀ (Q : SeqDom), hS Q = h → ∀ (P : DerivedConstants hG Q.L), P.Good → ∀ (hm : P.m₁ ≤ Q.mM)
      (Y : Set (Tor (ellT Q.L Q.mT))),
      Q.L * P.R₂ * Q.L ^ P.m₁ ≤ Q.L ^ Q.mM → 27 ≤ Q.R → P.ϱ ≤ ((Q.R * Q.L ^ Q.mM : ℕ) : ℝ) →
      10 * Q.L ^ Q.mM < Q.L ^ Q.mT → RetainedSupportWideCollar Q P.m₁ P.R₂ Y →
    ∀ (U U' V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N) {ε₁ ρ : ℝ},
      0 ≤ ε₁ → P.C_d' * ε₁ ≤ P.aV1' → C * (P.C_d * ε₁) ≤ min P.aV1 r →
      (Q.L : ℝ) ^ 2 * (P.B₃ * (C * (P.C_d * ε₁))) ≤ c →
      (∀ c, supportData hG Q P hm Y U c ∈ G.carrier) → (∀ c, supportData hG Q P hm Y U' c ∈ G.carrier) →
      SupportedRegularData (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) (supportData hG Q P hm Y U) ε₁ →
      SupportedRegularData (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) (supportData hG Q P hm Y U') ε₁ →
      SupportDeviationDefined hG Q P hm Y U V → SupportDeviationDefined hG Q P hm Y U' V →
      (∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC) → (∀ c, supportDeviation hG Q P hm Y U' V c ∈ G.lieC) →
      0 < ρ → ρ ≤ cρ → 16 * ρ ≤ P.C_d * ε₁ →
      ‖supportDeviation hG Q P hm Y U V‖ ≤ ρ → ‖supportDeviation hG Q P hm Y U' V‖ ≤ ρ →
    ∀ (d : SupportChart hG Q P hm Y U V) (d' : SupportChart hG Q P hm Y U' V),
      restrictSupport (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
          (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y)
          (d'.moved (supportDeviation hG Q P hm Y U' V)) =
        restrictSupport (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
          (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y)
          (d.moved (supportDeviation hG Q P hm Y U V)) := by
  obtain ⟨cSmall, hcSmall, hChart⟩ := supportChart_exists_eps G hG hGc hconn h hh
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_chart G hG hGc h hh
  obtain ⟨rMD, CMD, hrMD, hCMD, hMD⟩ := retained_background_moved_supported_regular G hGc (2 * h + 1)
  obtain ⟨cR, hcR0, hcR64, hcR⟩ := derived_R G hGc
  obtain ⟨cψ, hcψ, hψ⟩ := GroupMean.psi_mem_lie G hGc
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min cSmall cax, CMD, rMD, min cR (cψ / 3), lt_min hcSmall hcax, by linarith, hrMD,
    lt_min hcR0 (by positivity), ?_⟩
  intro Q hQh P hP hm Y hMesh h27 hϱ hTor hWide U U' V ε₁ ρ hε₁ hadm hCa hcs hmem hmem' hdata hdata' hdef hdef'
    hBl hB'l hρ0 hρc hρ16 hB hB' d d'
  exact derived_real_part_at hGc hComplex hQh hP hChart hAxC (by linarith) hMD hcR64 hcR hψ hMesh h27 hϱ hTor hWide
    U U' V hε₁ hadm hCa hcs hmem hmem' hdata hdata' hdef hdef' hBl hB'l hρ0 hρc hρ16 hB hB' d d'

end RetainedSmallField
end CoreLean

end
