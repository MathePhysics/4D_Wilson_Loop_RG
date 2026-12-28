module

public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.NearDerivBase
public import CoreLean.BGA5
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # Charts of unions of cubes of `π₀` at every scale

`zone_chart_nonempty` gives a chart of a union of cubes of `π_{l−1}` at a scale `l ≥ 1`. The proof uses the grid only
through the collar of the minimal sequence (`minimal_support_collar`), for which any grid of the mesh `M_c` with an index
`≥ 1` suffices, and `π₀` is the grid of `M_c` with the index `m_M − m_c ≥ 1`. So a chart exists at every scale `l ≤ k`,
also `l = 0`, for every union of cubes of `π₀`.
* `zone_setting_facts_all`, `zone_trivial_facts_all` : the facts of the setting and of the trivial pair.
* `zone_chart_all` : the chart. -/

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

/-- The facts of the setting of `def:derived-minimiser` on a union of cubes of `π₀`, at every scale. -/
theorem zone_setting_facts_all (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {l : ℕ}
    (hl : l ≤ S.k) {Q0 : Set (Tor (ellT S.L S.mT))} (hQc : IsCubeUnion S (gridSide S (S.L ^ S.mM) 0) Q0) :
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
  have hX : IsCubeUnion S (gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + 0)) Q0 := by
    rw [← gridSide_eq_mc S (by omega : Q.mc ≤ S.mM)]; exact hQc
  have hWide0 := minimal_support_collar S (m₁ := Q.P.m₁) (by omega : 1 ≤ S.mM - Q.mc + 0)
    (by have := S.mM_le; omega) hl Q.mc_le hX hMesh
  have hcol : SupportCollar TQ Xf := WalkFamilies.supportCollar_of_wide _ Q.m₁_le _ hWide0 hR₂2
  have hRM : 2 * TQ.L ≤ TQ.R * TQ.L ^ TQ.mM :=
    WalkFamilies.reblock_two_L_le _ Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1
  have hempty : ∀ i, l < i → DQ.Ω i = ∅ := fun i hi => minimalSeq_Ω_of_lt hl Q.mc_le hi
  have hWide : RetainedSupportWideCollar DQ Q.P.m₁ Q.P.R₂ Q0 :=
    minimal_support_collar S (m₁ := Q.P.m₁) (by omega : 1 ≤ S.mM - Q.mc + 0) (by have := S.mM_le; omega)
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

/-- The trivial pair satisfies the hypotheses of `def:derived-minimiser` on a union of cubes of `π₀`. -/
theorem zone_trivial_facts_all (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {l : ℕ} (hl : l ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) 0) Z) :
    (∀ c, zoneV0 S Q Z l hl c ∈ G.carrier) ∧
      (∀ ε', 0 ≤ ε' → SupportedRegularData (zoneT S Q Z l hl) (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z)
        (zoneV0 S Q Z l hl) ε') ∧
      SupportedMinimalField (zoneT S Q Z l hl) hG (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z) Q.P.aV0
        (zoneV0 S Q Z l hl) (zoneOne S Q Z l hl) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc (hS R₀) hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc (hS R₀) hh
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts_all G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl hZ
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  -- the trivial configuration
  have hone : supportedConfigValue (zoneT S Q Z l hl) (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z)
      (zoneOne S Q Z l hl) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  have hFG : LatticeKappa.IsGField G (supportedConfigValue (zoneT S Q Z l hl)
      (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z) (zoneOne S Q Z l hl)) := by
    rw [hone]; intro _ _; exact G.carrier.one_mem
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((zoneT S Q Z l hl).ef ⁻¹' (zoneT S Q Z l hl).Ω i ∩
      (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z)) μ ν x →
      hs ((plaq (supportedConfigValue (zoneT S Q Z l hl) (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z)
        (zoneOne S Q Z l hl)) μ ν x : Mat) - 1) ≤ 0 * (a0 (zoneT S Q Z l hl) /
          sp (zoneT S Q Z l hl).L (zoneT S Q Z l hl).k i) ^ 2 := fun i μ ν x _ _ => by
    rw [hone, LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  have hmem := hMem (zoneT S Q Z l hl) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hcmem.le) hPl
  have hreg0 := hReg (zoneT S Q Z l hl) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hc8.le) hPl
  rw [mul_zero, mul_zero] at hreg0
  have hdata : ∀ ε', 0 ≤ ε' → SupportedRegularData (zoneT S Q Z l hl)
      (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z) (zoneV0 S Q Z l hl) ε' :=
    fun ε' hε' j μ ν x hp hw => (hreg0 j μ ν x hp hw).trans hε'
  -- the orbit of the trivial data, and the minimality of the trivial configuration
  have hOrb := hOrbC (zoneV0 S Q Z l hl) 0 le_rfl (by rw [e_aV1]; exact haV1.le) hmem (hdata 0 le_rfl)
  have hfib : zoneOne S Q Z l hl ∈ SupportedDataFibre (zoneT S Q Z l hl)
      (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z) (zoneV0 S Q Z l hl) := fun _ _ => rfl
  have hmin := hOrb.minimum_of_critical (zoneOne S Q Z l hl) hfib
    (baseOne_regular _ hG _ (by rw [e_aV0]; exact haV0.le)) (baseOne_critical _ hG _)
  exact ⟨hmem, hdata, hmin⟩

/-- **A chart of a union of cubes of `π₀` exists at every scale.** -/
theorem zone_chart_all {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {l : ℕ} (hl : l ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) 0) Z) : Nonempty (ZoneChart S Q Z l hl) := by
  obtain ⟨hmem, hdata, hmin⟩ := zone_trivial_facts_all G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl hZ
  obtain ⟨-, -, -, -, -, -, hMeshD, h27D, hϱD, hTorD, hWideD, -, -⟩ :=
    zone_setting_facts_all G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl hZ
  have hCd' := Q.P.C_d'_pos
  have haV1' := Q.P.aV1'_pos
  have hε : 0 ≤ cubeEps S Q := div_nonneg haV1'.le hCd'.le
  have hadm : Q.P.C_d' * cubeEps S Q ≤ Q.P.aV1' := by
    unfold cubeEps; rw [mul_div_cancel₀ _ hCd'.ne']
  obtain ⟨hΩ, D, F₀, hmove, hinner, hcont, hcov⟩ :=
    Q.P.uniform (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) rfl Q.m₁_le hMeshD h27D hϱD hTorD Z hWideD (cubeEps S Q) hε
      hadm (zoneV0 S Q Z l hl) (zoneOne S Q Z l hl) hmem (hdata _ hε) hmin
  exact ⟨⟨hΩ, D, F₀, hmove, hinner, hcont, hcov⟩⟩

end RetainedSmallField
end CoreLean

end
