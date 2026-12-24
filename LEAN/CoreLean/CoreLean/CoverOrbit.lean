module

public import CoreLean.CoverCrit
public import CoreLean.ZoneSelf

@[expose] public section

/-! # The lifted minimisers

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The lifted minimisers": "By Theorem
`thm:minimiser`(ii) on `𝕋'`, it lies in the orbit of `U'_j(e^{iB ∘ p})` under the gauge transformations with values
in `G` which are trivial on the determining set".

For real data `B` near `0`, `C(B) = E(B)^{u(B)}` is minimal for `e^{iB}` (the chart of `thm:background-field`(iii)),
hence regular with `a^v_0` and critical (`RetainedSupportedMinimalOrbitAt`). Its pull-back `C(B) ∘ p` has the data
`e^{iB ∘ p}` (`layerData_pullC`, `coverBond_zoneBond`), is regular and critical (`regular_pullC`, `critical_pullC`),
and so lies in the orbit of the configuration `C'(B ∘ p)` of the chart of `𝕋'`. Undoing the gauge transformations,
`E'(B ∘ p) = (E(B) ∘ p)^w` with `w` with values in `G` (`gauge_pullC`; `cover_orbit`).
* `norm_coverData_le`, `cover_orbit`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Cover

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma norm_coverData_le {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} {Q : PairSetting hG S} {Q' : PairSetting hG S'}
    {j : ℕ} {hj : j ≤ S.k} {hj' : j ≤ S'.k} (hc : IsCover S S' d) (B : LBond (zoneT S Q univ j hj) → Mat) :
    ‖(fun c'' => B (coverBond Q Q' hj hj' hc c''))‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm B _

/-- **The pull-back of the configuration of the polarisation is in the orbit of the configuration of the pulled-back
data** (see the module documentation). -/
theorem cover_orbit (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (S' : SeqDom) (Q' : PairSetting hG S'), S'.L = R₀.L → Q'.P.SameNumbers P₀ → Q'.P.ϱ ≤ Q'.layer.ϱb →
      2 * (27 + S'.L) * S'.L ^ Q'.mc ≤ S'.L ^ S'.mM →
    ∀ {d : ℕ} (hc : IsCover S S' d) {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (hj' : j ≤ S'.k)
      (c : ZoneChart S Q univ j hj) (c' : ZoneChart S' Q' univ j hj') (B : LBond (zoneT S Q univ j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ → ‖B‖ < Q.P.C_d * cubeEps S Q →
      ‖B‖ < Q'.P.C_d * cubeEps S' Q' →
    ∃ w : Site (SequenceAverages.N0 S') → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      (zoneE (S := S') c' (fun c'' => B (coverBond Q Q' hj hj' hc c'')) : Config N (SequenceAverages.N0 S')) =
        (pullC (coverDvd hc 0) (zoneE (S := S) c B)).gauge w := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, -, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min rM (P₀.aV1 / CM) := ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by rw [hr₃d]; exact lt_min hrM (div_pos haV1 hCM)
  have hr₃M : r₃ ≤ rM := by rw [hr₃d]; exact min_le_left _ _
  have hr₃V1 : CM * r₃ ≤ P₀.aV1 := by
    have : r₃ ≤ P₀.aV1 / CM := by rw [hr₃d]; exact min_le_right _ _
    rw [le_div_iff₀ hCM] at this; linarith only [this]
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM S' Q' hSL' hSame' hϱ' hM' d hc j hj1 hj hj' c c' B hB hBr hBc hBc'
  set B' : LBond (zoneT S' Q' univ j hj') → Mat := fun c'' => B (coverBond Q Q' hj hj' hc c'') with hB'd
  have hB' : ∀ cb, B' cb ∈ G.lie := fun cb => hB _
  have hB'n : ‖B'‖ ≤ ‖B‖ := norm_coverData_le hc B
  -- the orbits at the moved data, on the two tori
  have horb : ∀ {T₀ : SeqDom} (Q₀ : PairSetting hG T₀), T₀.L = R₀.L → Q₀.P.SameNumbers P₀ →
      Q₀.P.ϱ ≤ Q₀.layer.ϱb → 2 * (27 + T₀.L) * T₀.L ^ Q₀.mc ≤ T₀.L ^ T₀.mM → ∀ (hj₀ : j ≤ T₀.k)
      (B₀ : LBond (zoneT T₀ Q₀ univ j hj₀) → Mat), (∀ cb, B₀ cb ∈ G.lie) → ‖B₀‖ ≤ r₃ →
      RetainedSupportedMinimalOrbitAt hG (zoneT T₀ Q₀ univ j hj₀) ((zoneT T₀ Q₀ univ j hj₀).ef ⁻¹' univ)
        (retainedBackgroundMovedData (zoneV0 T₀ Q₀ univ j hj₀) B₀) Q₀.P.aV0 (Q₀.P.B₃ * (CM * ‖B₀‖)) :=
    fun {T₀} Q₀ hTL hS₀ hϱ₀ hM₀ hj₀ B₀ hB₀ hB₀r => by
      have hZ := isCubeUnion_univ T₀ T₀.mM (j - 1)
      obtain ⟨-, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
        zone_setting_facts G hG R₀ P₀ hP₀ T₀ Q₀ hTL hS₀ hϱ₀ hM₀ hj1 hj₀ hZ
      obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ T₀ Q₀ hTL hS₀ hϱ₀ hM₀ hj1 hj₀ hZ
      obtain ⟨hG', hreg⟩ := hMD (zoneT T₀ Q₀ univ j hj₀) hTL hRM univ hWide (zoneV0 T₀ Q₀ univ j hj₀) ‖B₀‖
        (norm_nonneg _) (hB₀r.trans hr₃M) (hV0reg _ (norm_nonneg _)) hV0G B₀ le_rfl hB₀
      refine hOrbC _ _ (by positivity) ?_ hG' hreg
      rw [show Q₀.P.aV1 = P₀.aV1 from hS₀.2.2.2.2.1]
      exact (mul_le_mul_of_nonneg_left hB₀r hCM.le).trans hr₃V1
  -- `C(B)` is minimal, regular and critical
  obtain ⟨hmin, huG⟩ := (show SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
      (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B)
      (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneEc c B).gauge (zoneU S Q hj c B))) ∧ ∀ x, zoneU S Q hj c B x ∈ G.carrier by
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBc (fun cb => G.lie_subset_lieC (hB cb))
    obtain ⟨-, hu, -, hm⟩ := hreal hB
    exact ⟨hm, hu⟩)
  obtain ⟨-, -, -, -, hcrit₁⟩ := horb Q hSL hSame hϱ hM hj B hB hBr
  have hCreg := (supportedRegular_univ_iff (zoneT S Q univ j hj) hG (show 0 ≤ Q.P.aV0 by rw [show Q.P.aV0 = P₀.aV0 from hSame.2.2.2.1]; exact haV0.le) _).1 hmin.2.1
  have hCcrit := (supportedCritical_univ_iff (zoneT S Q univ j hj) hG _).1 (hcrit₁ _ hmin)
  have hCfib := (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).1 hmin.1
  -- its pull-back
  have hPreg := regular_pullC Q Q' hj hj' hc hCreg
  have hPcrit := critical_pullC Q Q' hj hj' hGc hc hCcrit
  -- the fibre of the pull-back
  have hPfib : ∀ c'', layerData (zoneT S' Q' univ j hj') (pullC (coverDvd hc 0) ((zoneEc c B).gauge (zoneU S Q hj c B))) c'' =
      retainedBackgroundMovedData (zoneV0 S' Q' univ j hj') B' c'' := by
    intro c''
    obtain ⟨y, κ, rfl⟩ : ∃ y κ, c'' = zoneBond S' Q' hj' y κ := ⟨_, _, eq_zoneBond S' Q' hj' c''⟩
    erw [layerData_pullC Q Q' hj hj' hc]
    rw [hCfib]
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one, hB'd, coverBond_zoneBond]
  have haV0' : 0 ≤ Q'.P.aV0 := by rw [show Q'.P.aV0 = P₀.aV0 from hSame'.2.2.2.1]; exact haV0.le
  -- the orbit at `e^{iB ∘ p}`
  obtain ⟨U₂, -, -, hiff₂, hcrit₂⟩ := horb Q' hSL' hSame' hϱ' hM' hj' B' hB' (hB'n.trans hBr)
  obtain ⟨v, hvG, -, hv⟩ := (hiff₂ (restrictSupport (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ)
    (pullC (coverDvd hc 0) ((zoneEc c B).gauge (zoneU S Q hj c B))))).1
    ⟨(supportedFibre_univ_iff (zoneT S' Q' univ j hj') _ _).2 hPfib, (supportedRegular_univ_iff (zoneT S' Q' univ j hj') hG haV0' _).2 (by
        rw [show Q'.P.aV0 = Q.P.aV0 from (hSame'.2.2.2.1).trans hSame.2.2.2.1.symm]; exact hPreg),
      (supportedCritical_univ_iff (zoneT S' Q' univ j hj') hG _).2 hPcrit⟩
  -- `C'(B ∘ p)`
  obtain ⟨hmin', huG'⟩ := (show SupportedMinimalField (zoneT S' Q' univ j hj') hG ((zoneT S' Q' univ j hj').ef ⁻¹' univ) Q'.P.aV0
      (retainedBackgroundMovedData (zoneV0 S' Q' univ j hj') B')
      (restrictSupport (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ) ((zoneEc c' B').gauge (zoneU S' Q' hj' c' B'))) ∧
      ∀ x, zoneU S' Q' hj' c' B' x ∈ G.carrier by
    obtain ⟨-, -, hAll⟩ := c'.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B' (hB'n.trans_lt hBc') (fun cb => G.lie_subset_lieC (hB' cb))
    obtain ⟨-, hu, -, hm⟩ := hreal hB'
    exact ⟨hm, hu⟩)
  obtain ⟨v', hv'G, -, hv'⟩ := (hiff₂ _).1 ⟨hmin'.1, hmin'.2.1, hcrit₂ _ hmin'⟩
  set red := criticalRegularPeriodReduction (coverDvd hc 0) with hred
  refine ⟨(zoneU S' Q' hj' c' B')⁻¹ * (v' * (v⁻¹ * fun x : Site (SequenceAverages.N0 (zoneT S' Q' univ j hj')) => zoneU S Q hj c B (red x))), fun x => ?_, ?_⟩
  · exact G.carrier.mul_mem (G.carrier.inv_mem (huG' x)) (G.carrier.mul_mem (hv'G x)
      (G.carrier.mul_mem (G.carrier.inv_mem (hvG x)) (huG _)))
  · have h1 : restrictSupport (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ) (zoneEc c' B') = gaugeSupportedConfig (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ) (zoneU S' Q' hj' c' B')⁻¹
        (restrictSupport (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ) ((zoneEc c' B').gauge (zoneU S' Q' hj' c' B'))) := by
      rw [restrictSupport_gauge, gaugeSupportedConfig_inv_gaugeSupportedConfig]
    have hU₂ := congrArg (gaugeSupportedConfig (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ) v⁻¹) hv
    rw [gaugeSupportedConfig_inv_gaugeSupportedConfig] at hU₂
    have h2 : (pullC (coverDvd hc 0) ((zoneEc c B).gauge (zoneU S Q hj c B)) : Config N (SequenceAverages.N0 (zoneT S' Q' univ j hj'))) =
        (pullC (coverDvd hc 0) (zoneEc c B) : Config N (SequenceAverages.N0 (zoneT S' Q' univ j hj'))).gauge
          (fun x => zoneU S Q hj c B (red x)) := (gauge_pullC _ _ _).symm
    have h3 : restrictSupport (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ) (zoneEc c' B') = gaugeSupportedConfig (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ)
        ((zoneU S' Q' hj' c' B')⁻¹ * (v' * (v⁻¹ * fun x : Site (SequenceAverages.N0 (zoneT S' Q' univ j hj')) => zoneU S Q hj c B (red x))))
        (restrictSupport (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ) (pullC (coverDvd hc 0) (zoneEc c B) : Config N (SequenceAverages.N0 (zoneT S' Q' univ j hj')))) := by
      rw [h1, hv', ← hU₂, h2, restrictSupport_gauge, gaugeSupportedConfig_gaugeSupportedConfig,
        gaugeSupportedConfig_gaugeSupportedConfig, gaugeSupportedConfig_gaugeSupportedConfig]
      simp only [mul_assoc]
    have h4 := congrArg (supportedConfigValue (zoneT S' Q' univ j hj') ((zoneT S' Q' univ j hj').ef ⁻¹' univ)) h3
    rw [← restrictSupport_gauge, supportedConfigValue_univ, supportedConfigValue_univ] at h4
    exact h4

end Cover
end CoreLean

end
