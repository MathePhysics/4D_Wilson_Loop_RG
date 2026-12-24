module

public import CoreLean.LDR2
public import CoreLean.LP4f

@[expose] public section

/-! # `lem:derived-real-part`, LDR3: the derived configuration does not depend on the real part

**`lem:derived-real-part`** in the setting of `def:derived-minimiser`: for the minimal sequence of `X` of order `n`
(block size `M_c`, separation `27`, support `X`), gauge fields `U`, `U'` on the bonds of `X` whose data are regular with
one constant `ε₁` in the range of the theorem, and a configuration `𝐔` whose deviations `B`, `B'` are defined, with values
in `𝔤^c`, `‖B‖_∞, ‖B'‖_∞ ≤ ρ`, `16ρ ≤ C_dε₁`, `ρ ≤ c_ρ`: `U_{n,X}(𝐔; U) = U_{n,X}(𝐔; U')` on the bonds of `X`.
The charts of `derivedMinimiserOn` exist under these hypotheses (`supportChart_exists_eps`, with the orbit of
`DerivedConstants.Good`), and any two are compared by `derived_real_part_at` (LDR2).
* `derived_chart_exists`, `derived_real_part_minimal`. -/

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

/-- A chart at `(U, 𝐔)` with the constant `ε₁` exists. -/
theorem derived_chart_exists {h : ℕ} (hQh : hS Q = h) (hP : P.Good) {cSmall : ℝ}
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
    (hMesh : Q.L * P.R₂ * Q.L ^ P.m₁ ≤ Q.L ^ Q.mM) (h27 : 27 ≤ Q.R) (hϱ : P.ϱ ≤ ((Q.R * Q.L ^ Q.mM : ℕ) : ℝ))
    (hTor : 10 * Q.L ^ Q.mM < Q.L ^ Q.mT) (hWide : RetainedSupportWideCollar Q P.m₁ P.R₂ Y)
    (U V : SupportedConfig T Yf N) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hadm : P.C_d' * ε₁ ≤ P.aV1')
    (hεa : ε₁ ≤ P.aV1) (hcs : (Q.L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ cSmall)
    (hmem : ∀ c, supportData hG Q P hm Y U c ∈ G.carrier)
    (hdata : SupportedRegularData T Yf (supportData hG Q P hm Y U) ε₁)
    (hdef : SupportDeviationDefined hG Q P hm Y U V) (hsmall : ‖supportDeviation hG Q P hm Y U V‖ < P.C_d * ε₁) :
    Nonempty (SupportChart hG Q P hm Y U V) := by
  obtain ⟨hm₂, -, hR₂, haV0, haV1, hB₃, hOrb⟩ := hP
  have hLpos : 0 < Q.L := Q.Lpos
  have hR₂2 : 2 ≤ P.R₂ := by have := Q.three_le_L; nlinarith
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
  have hOrbU := hOrb (T) rfl rfl hRT hTor' Y hWide (supportData hG Q P hm Y U) ε₁ hε₁ hεa hmem hdata
  have hB₃0 : 0 ≤ P.B₃ := by linarith
  obtain ⟨d, -⟩ := hChart Q hQh P hm Y hMesh h27 hϱ hTor hWide hcol hRM U V hε₁ hadm hcs hB₃0 hmem hdata hdef
    hsmall hOrbU
  exact ⟨d⟩

end Fixed

/-- **`lem:derived-real-part`** for the derived configuration of the minimal sequence of `X`. -/
theorem derived_real_part_minimal (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r cρ : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧ 0 < cρ ∧
    ∀ (S : SeqDom), hS S = h → ∀ (P : DerivedConstants hG S.L), P.Good →
    ∀ (mc n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ),
      1 ≤ j → mc + j ≤ S.mT + S.k → IsCubeUnion S (gridSide S (S.L ^ mc) j) X →
      S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc → P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ) → 10 * S.L ^ mc < S.L ^ S.mT →
    ∀ (U U' V : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N) {ε₁ ρ : ℝ},
      0 ≤ ε₁ → P.C_d' * ε₁ ≤ P.aV1' → C * (P.C_d * ε₁) ≤ min P.aV1 r →
      (S.L : ℝ) ^ 2 * (P.B₃ * (C * (P.C_d * ε₁))) ≤ c →
      (∀ c, derivedData S hG P mc n hn hmc hm X U c ∈ G.carrier) →
      (∀ c, derivedData S hG P mc n hn hmc hm X U' c ∈ G.carrier) →
      SupportedRegularData (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) (derivedData S hG P mc n hn hmc hm X U) ε₁ →
      SupportedRegularData (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) (derivedData S hG P mc n hn hmc hm X U') ε₁ →
      DeviationDefined S hG P mc n hn hmc hm X U V → DeviationDefined S hG P mc n hn hmc hm X U' V →
      (∀ c, derivedDeviation S hG P mc n hn hmc hm X U V c ∈ G.lieC) →
      (∀ c, derivedDeviation S hG P mc n hn hmc hm X U' V c ∈ G.lieC) →
      0 < ρ → ρ ≤ cρ → 16 * ρ ≤ P.C_d * ε₁ →
      ‖derivedDeviation S hG P mc n hn hmc hm X U V‖ ≤ ρ → ‖derivedDeviation S hG P mc n hn hmc hm X U' V‖ ≤ ρ →
      restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
          (derivedMinimiserOn S hG P mc n hn hmc hm X U' V) =
        restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
          (derivedMinimiserOn S hG P mc n hn hmc hm X U V) := by
  classical
  obtain ⟨cSmall, hcSmall, hChart⟩ := supportChart_exists_eps G hG hGc hconn h hh
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_chart G hG hGc h hh
  obtain ⟨rMD, CMD, hrMD, hCMD, hMD⟩ := retained_background_moved_supported_regular G hGc (2 * h + 1)
  obtain ⟨cR, hcR0, hcR64, hcR⟩ := derived_R G hGc
  obtain ⟨cψ, hcψ, hψ⟩ := GroupMean.psi_mem_lie G hGc
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min cSmall cax, CMD, rMD, min cR (cψ / 3), lt_min hcSmall hcax, by linarith, hrMD,
    lt_min hcR0 (by positivity), ?_⟩
  intro S hSh P hP mc n hn hmc hm X j hj hjk hX hMesh hϱ hTor U U' V ε₁ ρ hε₁ hadm hCa hcs hmem hmem' hdata hdata'
    hdef hdef' hBl hB'l hρ0 hρc hρ16 hB hB'
  have hQh : hS (derivedSeq S hG P mc n hn hmc X) = h := hSh
  have hWide : RetainedSupportWideCollar (derivedSeq S hG P mc n hn hmc X) P.m₁ P.R₂ X :=
    minimal_support_collar S hj hjk hn hmc hX hMesh
  have h27 : 27 ≤ (derivedSeq S hG P mc n hn hmc X).R := le_rfl
  have hϱ' : P.ϱ ≤ (((derivedSeq S hG P mc n hn hmc X).R * (derivedSeq S hG P mc n hn hmc X).L ^
      (derivedSeq S hG P mc n hn hmc X).mM : ℕ) : ℝ) := hϱ
  -- the range of `ε₁`
  have hCd := P.one_le_C_d
  have hCdε : ε₁ ≤ P.C_d * ε₁ := le_mul_of_one_le_left hε₁ hCd
  have hCCd : P.C_d * ε₁ ≤ CMD * (P.C_d * ε₁) := le_mul_of_one_le_left (by positivity) (by linarith)
  have hεa : ε₁ ≤ P.aV1 := hCdε.trans (hCCd.trans (hCa.trans (min_le_left _ _)))
  have hB₃ : (0 : ℝ) ≤ P.B₃ := by have := hP.2.2.2.2.2.1; linarith
  have hcsm : (S.L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ cSmall := by
    have h1 : (S.L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ (S.L : ℝ) ^ 2 * (P.B₃ * (CMD * (P.C_d * ε₁))) := by
      gcongr; exact hCdε.trans hCCd
    linarith [min_le_left cSmall cax]
  -- the two charts
  have hsmall : ‖derivedDeviation S hG P mc n hn hmc hm X U V‖ < P.C_d * ε₁ := by linarith
  have hsmall' : ‖derivedDeviation S hG P mc n hn hmc hm X U' V‖ < P.C_d * ε₁ := by linarith
  have hne := derived_chart_exists hQh hP hChart hMesh h27 hϱ' hTor hWide U V hε₁ hadm hεa hcsm hmem hdata hdef
    hsmall
  have hne' := derived_chart_exists hQh hP hChart hMesh h27 hϱ' hTor hWide U' V hε₁ hadm hεa hcsm hmem' hdata'
    hdef' hsmall'
  have hD : Nonempty (DerivedChart S hG P mc n hn hmc hm X U V) := ⟨(Classical.choice hne).toDerived⟩
  have hD' : Nonempty (DerivedChart S hG P mc n hn hmc hm X U' V) := ⟨(Classical.choice hne').toDerived⟩
  have e : derivedMinimiserOn S hG P mc n hn hmc hm X U V = (Classical.choice hD).config := by
    simp only [derivedMinimiserOn, dif_pos hD]
  have e' : derivedMinimiserOn S hG P mc n hn hmc hm X U' V = (Classical.choice hD').config := by
    simp only [derivedMinimiserOn, dif_pos hD']
  rw [e, e', DerivedChart.config_eq, DerivedChart.config_eq]
  exact derived_real_part_at hGc hComplex hQh hP hChart hAxC (by linarith) hMD hcR64 hcR hψ hMesh h27 hϱ' hTor
    hWide U U' V hε₁ hadm hCa hcs hmem hmem' hdata hdata' hdef hdef' hBl hB'l hρ0 hρc hρ16 hB hB'
    (Classical.choice hD).toSupport (Classical.choice hD').toSupport

end RetainedSmallField
end CoreLean

end
