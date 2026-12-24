module

public import CoreLean.NearDerivIIIOrbit
public import CoreLean.PolarisationChart
public import CoreLean.PolarisationSeq

@[expose] public section

/-! # The minimal configurations of a chart at real data

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "the restriction of `U_j(e^{iB})`
to `□₀` is minimal for its data, hence in the orbit of `W_j(𝓑(B))` under `𝒢_𝐁` (Theorem `thm:minimiser`(ii) and
Theorem `thm:support`)".

For a chart of the minimal sequence of a union `Z` of cubes and small real data `B`, the gauge-fixed configuration
`C(B) = (e^{ia₀𝓗(B)})^{u(B)}` of the chart is minimal and critical for the data `e^{iB}`, and the orbit property of the
support theorem holds at these data (`zone_chart_orbit_facts`); this is the first part of the proof of
`zone_real_orbit`, for one chart.
* `zoneGauge`, `zone_chart_orbit_facts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The gauge transformation `u(B)` of a chart**, which takes `e^{ia₀𝓗(B)}` to the axial gauge. -/
def zoneGauge {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat) :
    Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ :=
  principalAdmissibleTransformation (zoneT S Q Z j hj) .mean
    (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneOne S Q Z j hj))
    (zoneE (S := S) c B)

open Classical in
/-- **The minimal configurations of a chart at real data** (see the module documentation). -/
theorem zone_chart_orbit_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ → ‖B‖ < Q.P.C_d * cubeEps S Q →
    ∃ α : ℝ, (∀ x, zoneGauge c B x ∈ G.carrier) ∧ 0 ≤ α ∧ α ≤ Q.P.aV0 ∧
      SupportedMinimalField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) Q.P.aV0
        (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B)
        (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          ((zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge (zoneGauge c B))) ∧
      SupportedCriticalField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          ((zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge (zoneGauge c B))) ∧
      RetainedSupportedMinimalOrbitAt hG (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
        (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B) Q.P.aV0 α := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  have hB₃0 : 0 < P₀.B₃ := lt_of_lt_of_le one_pos hB₃
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min rM (min (P₀.aV1 / CM) (P₀.aV0 / (P₀.B₃ * CM))) := ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by
    rw [hr₃d]; exact lt_min hrM (lt_min (div_pos haV1 hCM) (div_pos haV0 (by positivity)))
  have hr₃M : r₃ ≤ rM := by rw [hr₃d]; exact min_le_left _ _
  have hr₃V1 : CM * r₃ ≤ P₀.aV1 := by
    have : r₃ ≤ P₀.aV1 / CM := by rw [hr₃d]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hCM] at this; linarith only [this]
  have hr₃a : P₀.B₃ * (CM * r₃) ≤ P₀.aV0 := by
    have : r₃ ≤ P₀.aV0 / (P₀.B₃ * CM) := by rw [hr₃d]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c B hB hBr hBc
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  obtain ⟨-, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hTL : (zoneT S Q Z j hj).L = R₀.L := hSL
  -- the orbit at the moved data
  obtain ⟨hG', hreg⟩ := hMD (zoneT S Q Z j hj) hTL hRM Z hWide (zoneV0 S Q Z j hj) ‖B‖ (norm_nonneg _)
    (hBr.trans hr₃M) (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
  have horb := hOrbC _ _ (by positivity) (by rw [e_aV1]; exact (mul_le_mul_of_nonneg_left hBr hCM.le).trans hr₃V1)
    hG' hreg
  -- the minimal configuration of the chart
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBc (fun cb => G.lie_subset_lieC (hB cb))
  obtain ⟨-, hu, -, hm⟩ := hreal hB
  have horb2 := horb
  obtain ⟨-, -, -, -, hcrit⟩ := horb2
  refine ⟨Q.P.B₃ * (CM * ‖B‖), hu, by rw [e_B₃]; positivity, ?_, hm, hcrit _ hm, horb⟩
  rw [e_B₃, e_aV0]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr hCM.le) hB₃0.le).trans hr₃a

end RetainedSmallField
end CoreLean

end
