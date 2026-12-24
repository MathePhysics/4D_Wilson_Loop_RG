module

public import CoreLean.NearDerivIIIOrbit
public import CoreLean.NearTorusCube2

@[expose] public section

/-! # The configurations of data related on the retained bonds

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-function`(i): "By the covariance of the averages …
`e^{iB_{v'}(c)} = g(c₋)e^{iB_v(c)}g(c₊)^{−1}` for the bonds `c` of the layers" of `𝐁_j(Z)`, the bonds whose blocks lie in
`Z`. The sequence `zoneT` of `Z` lives on the torus (`Ω₀ = 𝕋`), and the data of the bonds of its layers which leave the
support `Z` are not constrained by a configuration on `Z`; the relation holds on the retained bonds, those with both
ends in `Z`.

`zone_real_orbit` with the relation of the data on the retained bonds only: the fibre, the minimal fields, and the orbit
statement depend on the data there only (`fibre_congr`), so the argument of `zone_real_orbit` applies verbatim, with
`fibre_congr` in the place of the equality of the data.
* `zone_real_orbit_R`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`zone_real_orbit` with the relation on the retained bonds** (see the module documentation). -/
theorem zone_real_orbit_R (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j hj) (B₁ B₂ : LBond (zoneT S Q Z j hj) → Mat),
      (∀ cb, B₁ cb ∈ G.lie) → (∀ cb, B₂ cb ∈ G.lie) → ‖B₁‖ ≤ r₃ → ‖B₂‖ ≤ r₃ →
      ‖B₁‖ < Q.P.C_d * cubeEps S Q → ‖B₂‖ < Q.P.C_d * cubeEps S Q →
    ∀ g : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, g x ∈ G.carrier) →
      (∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
        gaugeLayerData (zoneT S Q Z j hj) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B₁) g cb =
          retainedBackgroundMovedData (zoneV0 S Q Z j hj) B₂ cb) →
    ∃ w : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) =
        gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) w
          (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
            (zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  obtain ⟨δc, hδc, hCov⟩ := retained_support_problem_covariance hG hGc hconn R₀.L R₀.three_le_L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  have hB₃0 : 0 < P₀.B₃ := lt_of_lt_of_le one_pos hB₃
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min rM (min (P₀.aV1 / CM) (min (δc / (P₀.B₃ * CM)) (P₀.aV0 / (P₀.B₃ * CM)))) :=
    ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by
    rw [hr₃d]
    exact lt_min hrM (lt_min (div_pos haV1 hCM) (lt_min (div_pos hδc (by positivity)) (div_pos haV0 (by positivity))))
  have hr₃M : r₃ ≤ rM := by rw [hr₃d]; exact min_le_left _ _
  have hr₃V1 : CM * r₃ ≤ P₀.aV1 := by
    have : r₃ ≤ P₀.aV1 / CM := by rw [hr₃d]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hCM] at this; linarith only [this]
  have hr₃δ : P₀.B₃ * (CM * r₃) ≤ δc := by
    have : r₃ ≤ δc / (P₀.B₃ * CM) := by
      rw [hr₃d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  have hr₃a : P₀.B₃ * (CM * r₃) ≤ P₀.aV0 := by
    have : r₃ ≤ P₀.aV0 / (P₀.B₃ * CM) := by
      rw [hr₃d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c B₁ B₂ hB₁ hB₂ hB₁r hB₂r hB₁c hB₂c g hg hrel
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  obtain ⟨hcol, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hTL : (zoneT S Q Z j hj).L = R₀.L := hSL
  -- the orbits at the moved data
  have horb : ∀ B : LBond (zoneT S Q Z j hj) → Mat, (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ →
      RetainedSupportedMinimalOrbitAt hG (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B) Q.P.aV0 (Q.P.B₃ * (CM * ‖B‖)) :=
    fun B hB hBr => by
      obtain ⟨hG', hreg⟩ := hMD (zoneT S Q Z j hj) hTL hRM Z hWide (zoneV0 S Q Z j hj) ‖B‖ (norm_nonneg _) (hBr.trans hr₃M)
        (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
      refine hOrbC _ _ (by positivity) ?_ hG' hreg
      rw [e_aV1]
      exact (mul_le_mul_of_nonneg_left hBr hCM.le).trans hr₃V1
  -- the minimisers of the chart
  obtain ⟨-, -, hAll⟩ := c.move
  have hmin : ∀ B : LBond (zoneT S Q Z j hj) → Mat, (∀ cb, B cb ∈ G.lie) → ‖B‖ < Q.P.C_d * cubeEps S Q →
      ∃ u : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
        SupportedMinimalField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) Q.P.aV0 (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B)
          (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge u)) := fun B hB hBr => by
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBr (fun cb => G.lie_subset_lieC (hB cb))
    obtain ⟨-, hu, -, hm⟩ := hreal hB
    exact ⟨_, hu, hm⟩
  obtain ⟨u₁, hu₁, hm₁⟩ := hmin B₁ hB₁ hB₁c
  obtain ⟨u₂, hu₂, hm₂⟩ := hmin B₂ hB₂ hB₂c
  set M₁ := restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge u₁) with hM₁
  set M₂ := restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge u₂) with hM₂
  -- `M₁` is regular with the constant `B₃C_{MD}‖B₁‖`
  obtain ⟨U₁, hU₁reg, -, hiff₁, hcrit₁⟩ := horb B₁ hB₁ hB₁r
  obtain ⟨v₁, hv₁G, -, hv₁⟩ := (hiff₁ M₁).1 ⟨hm₁.1, hm₁.2.1, hcrit₁ M₁ hm₁⟩
  have hM₁reg : SupportedRegularField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) M₁ (Q.P.B₃ * (CM * ‖B₁‖)) := by
    rw [hv₁]; exact gauge_supported_regular (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) hComplex v₁ hv₁G U₁ hU₁reg
  -- `M₁^g` is critical, regular, and in the fibre of `e^{iB₂}`
  have hα : 0 ≤ Q.P.B₃ * (CM * ‖B₁‖) := by rw [e_B₃]; positivity
  have hαr : Q.P.B₃ * (CM * ‖B₁‖) ≤ P₀.B₃ * (CM * r₃) := by
    rw [e_B₃]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB₁r hCM.le) hB₃0.le
  obtain ⟨hbij, -, hcritmap, -, -⟩ := hCov (zoneT S Q Z j hj) hTL hRM ((zoneT S Q Z j hj).ef ⁻¹' Z) hcol _ hα (hαr.trans hr₃δ)
    (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B₁) g hg
  have hXmem := hbij.mapsTo ⟨hm₁.1, hM₁reg⟩
  have hXcrit := hcritmap M₁ ⟨hm₁.1, hM₁reg⟩ (hcrit₁ M₁ hm₁)
  replace hXmem : gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) g M₁ ∈
      SupportedDataFibre (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
        (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B₂) ∩
      {U | SupportedRegularField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) U (Q.P.B₃ * (CM * ‖B₁‖))} :=
    ⟨(fibre_congr hrel) ▸ hXmem.1, hXmem.2⟩
  have hXreg : SupportedRegularField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) g M₁) Q.P.aV0 :=
    ⟨hXmem.2.1, retainedBaseFieldBounds_mono hXmem.2.2 (by rw [e_aV0]; exact hαr.trans hr₃a)⟩
  -- the orbit at `e^{iB₂}`
  obtain ⟨U₂, -, -, hiff₂, hcrit₂⟩ := horb B₂ hB₂ hB₂r
  obtain ⟨v, hvG, -, hv⟩ := (hiff₂ (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) g M₁)).1 ⟨hXmem.1, hXreg, hXcrit⟩
  obtain ⟨v', hv'G, -, hv'⟩ := (hiff₂ M₂).1 ⟨hm₂.1, hm₂.2.1, hcrit₂ M₂ hm₂⟩
  have hU₂ : U₂ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v⁻¹ (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) g M₁) := by
    rw [hv, gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel, gaugeSupportedConfig_one]
  have hM₂' : M₂ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (v' * v⁻¹ * g) M₁ := by
    rw [hv', hU₂, gaugeSupportedConfig_gaugeSupportedConfig, gaugeSupportedConfig_gaugeSupportedConfig, mul_assoc]
  -- undo `u(B₁)`, `u(B₂)`
  have hR₁ : M₁ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) u₁ (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) :=
    restrictSupport_gauge (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) _ u₁
  have hR₂ : restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) u₂⁻¹ M₂ := by
    have h := restrictSupport_gauge (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
      (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) u₂
    have h1 := gaugeSupportedConfig_gaugeSupportedConfig u₂ u₂⁻¹ (restrictSupport (zoneT S Q Z j hj)
      ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
    have h2 : gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (u₂⁻¹ * u₂)
        (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) =
        restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) := by
      rw [inv_mul_cancel]; exact gaugeSupportedConfig_one _
    exact h2.symm.trans (h1.symm.trans (congrArg _ h.symm))
  refine ⟨u₂⁻¹ * (v' * v⁻¹ * g) * u₁, fun x => ?_, ?_⟩
  · have := G.carrier.inv_mem (hu₂ x)
    have := G.carrier.inv_mem (hvG x)
    exact G.carrier.mul_mem (G.carrier.mul_mem ‹_› (G.carrier.mul_mem (G.carrier.mul_mem (hv'G x) ‹_›) (hg x)))
      (hu₁ x)
  · have e1 := gaugeSupportedConfig_gaugeSupportedConfig u₁ (v' * v⁻¹ * g) (restrictSupport (zoneT S Q Z j hj)
      ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
    have e2 := gaugeSupportedConfig_gaugeSupportedConfig ((v' * v⁻¹ * g) * u₁) u₂⁻¹ (restrictSupport (zoneT S Q Z j hj)
      ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
    refine hR₂.trans ((congrArg _ (hM₂'.trans ((congrArg _ hR₁).trans e1))).trans ?_)
    rw [e2]
    congr 1
    simp only [mul_assoc]

end RetainedSmallField
end CoreLean

end
