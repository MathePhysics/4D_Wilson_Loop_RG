module

public import CoreLean.MinSums10
public import CoreLean.ZoneOrbit

@[expose] public section

/-! # `lem:minimal-sums`(iii), MS11: the isometries map the minimal configurations onto the minimal configurations

BALABAN_CORE.tex, `lem:minimal-sums`(iii): "For real `B_m` with `‖B_m‖_∞ < C_dε_*`, `U ↦ rU` maps the minimal
configurations of `𝖲_m` for `e^{iB_m}` onto those for `e^{irB_m}`."

The core's proof: "By Lemma `lem:average`(iv) for the averages of all orders, `rU` has the data `rV` if `U` has the data
`V` […]; the action and the sets `𝔘(ε₀)` of the sequences `𝖲_i` […] are invariant under `r`; so `r` maps the configurations
which are minimal […] onto those for `e^{irB_m}`, and by the first step these are the minimal configurations."

Here the minimal configurations of `fullSeq S j` for `e^{iB}` are the transforms `E^w` of `E = e^{ia₀𝓗_j(B)}` by
`G`-valued `w` with the data `e^{iB}` (`zone_minimal_orbit`), and the transport of the averages, `lem:average`(iv), is
`zone_layerData_config`, which holds at the configurations satisfying the cone conditions: these hold at `E` for small `B`
(`zone_cone_iso`), hence at every `E^w` (`coneIso_gauge`). The averages are not transported at arbitrary competitors:
`r(E^w)` lies in the fibre of the transported data, is regular (`zone_regularField_config`, `gauge_supported_regular`) and
critical (`criticalField_config`, `retained_support_problem_covariance`), hence is minimal by the orbit statement of the
minimal sequence (`RetainedSupportedMinimalOrbitAt.minimum_of_critical`), which replaces the comparison with the
competitors. Conversely, a configuration `E^w` whose transport lies in the fibre of the transported data lies itself in
the fibre of `e^{iB}` (the transport of the averages inverted) and is minimal by the same argument.

* `zone_iso_minimal`: both directions on the supported problem of the minimal sequence of `𝕋`; the preamble is that of
  `zone_iso_orbit`.
* `minimal_sums_iii_map`: the statement on `fullSeq S j`, for real `B` with `‖B‖_∞ < min{ρ_r, C_dε_*}`, the number `ρ_r`
  chosen before the setting and the chart (the minimum of the radii of the orbit statements and of the cone conditions,
  `zone_seqIso_unif`, `zone_cone_iso_unif`; numbers of `L`, `G`, `P₀`); the core's radius is `C_dε_*`.
* `zone_iso_minimal`, `minimal_sums_iii_map`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The transport of a minimal configuration `E^w` is minimal for the transported data, and conversely** (see the
module documentation). -/
theorem zone_iso_minimal (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) (B B' : LBond (zoneT S Q univ j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → (∀ cb, B' cb ∈ G.lie) → ‖B‖ ≤ r₃ → ‖B'‖ ≤ r₃ →
      ‖B‖ < Q.P.C_d * cubeEps S Q → ‖B'‖ < Q.P.C_d * cubeEps S Q →
    ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j),
      P.SeqIso (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneEc c B) →
      (∀ cb : LBond (zoneT S Q univ j hj), P.ConeIso (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (zoneEc c B)
        (fun l => SignedPerm.levelTrans (zoneT S Q univ j hj) l t) cb.1.1 cb.1.2.2 (crd (zoneT S Q univ j hj) cb.1.1 cb.1.2.1)) →
      (∀ y κ, B' (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneBond S Q hj y κ)) =
        if P.neg κ then -B (zoneBond S Q hj y κ) else B (zoneBond S Q hj y κ)) →
    ∀ w : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) →
      ((∀ c', layerData (zoneT S Q univ j hj) ((zoneEc c B).gauge w) c' =
          retainedBackgroundMovedData (zoneV0 S Q univ j hj) B c') →
        SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
          (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B')
          (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
            (P.config t ((zoneEc c B).gauge w)))) ∧
      ((∀ c', layerData (zoneT S Q univ j hj) (P.config t ((zoneEc c B).gauge w)) c' =
          retainedBackgroundMovedData (zoneV0 S Q univ j hj) B' c') →
        SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
          (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B)
          (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneEc c B).gauge w))) := by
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
  intro S Q hSL hSame hϱ hM j hj1 hj c B B' hB hB' hBr hB'r hBc hB'c P t ht hs hcone hrel w hwG
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have hZ := isCubeUnion_univ S S.mM (j - 1)
  obtain ⟨hcol, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hTL : (zoneT S Q univ j hj).L = R₀.L := hSL
  -- the orbits at the moved data
  have horb : ∀ B : LBond (zoneT S Q univ j hj) → Mat, (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ →
      RetainedSupportedMinimalOrbitAt hG (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) Q.P.aV0
        (Q.P.B₃ * (CM * ‖B‖)) :=
    fun B hB hBr => by
      obtain ⟨hG', hreg⟩ := hMD (zoneT S Q univ j hj) hTL hRM univ hWide (zoneV0 S Q univ j hj) ‖B‖ (norm_nonneg _)
        (hBr.trans hr₃M) (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
      refine hOrbC _ _ (by positivity) ?_ hG' hreg
      rw [e_aV1]
      exact (mul_le_mul_of_nonneg_left hBr hCM.le).trans hr₃V1
  -- the minimisers of the chart
  obtain ⟨-, -, hAll⟩ := c.move
  have hmin : ∀ B : LBond (zoneT S Q univ j hj) → Mat, (∀ cb, B cb ∈ G.lie) → ‖B‖ < Q.P.C_d * cubeEps S Q →
      ∃ u : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
        SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0 (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B)
          (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneEc c B).gauge u)) :=
    fun B hB hBr => by
      obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBr (fun cb => G.lie_subset_lieC (hB cb))
      obtain ⟨-, hu, -, hm⟩ := hreal hB
      exact ⟨_, hu, hm⟩
  obtain ⟨u₁, hu₁, hm₁⟩ := hmin B hB hBc
  -- `M₁ = C(B)` is regular with the constant `α₁ = B₃C_{MD}‖B‖`, and critical
  obtain ⟨U₁, hU₁reg, -, hiff₁, hcrit₁⟩ := horb B hB hBr
  have hm₁c := hcrit₁ _ hm₁
  obtain ⟨v₁, hv₁G, -, hv₁⟩ := (hiff₁ _).1 ⟨hm₁.1, hm₁.2.1, hm₁c⟩
  have hM₁reg : SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneEc c B).gauge u₁))
      (Q.P.B₃ * (CM * ‖B‖)) := by
    rw [hv₁]; exact gauge_supported_regular (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) hComplex v₁ hv₁G U₁ hU₁reg
  have hα : 0 ≤ Q.P.B₃ * (CM * ‖B‖) := by rw [e_B₃]; positivity
  have hαr : Q.P.B₃ * (CM * ‖B‖) ≤ P₀.B₃ * (CM * r₃) := by
    rw [e_B₃]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr hCM.le) hB₃0.le
  have hαδ := hαr.trans hr₃δ
  have hαa : Q.P.B₃ * (CM * ‖B‖) ≤ Q.P.aV0 := by rw [e_aV0]; exact hαr.trans hr₃a
  -- `e^{ia₀𝓗(B)} = C(B)^{u(B)^{-1}}` is critical and regular
  have hE₁M : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (zoneEc c B) =
      gaugeSupportedConfig (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) u₁⁻¹
        (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneEc c B).gauge u₁)) := by
    rw [restrictSupport_gauge, gaugeSupportedConfig_inv_gaugeSupportedConfig]
  obtain ⟨hbij₁, -, hcritmap₁, -, -⟩ := hCov (zoneT S Q univ j hj) hTL hRM ((zoneT S Q univ j hj).ef ⁻¹' univ) hcol _ hα hαδ
    (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) u₁⁻¹ (fun x => G.carrier.inv_mem (hu₁ x))
  have hE₁mem := hbij₁.mapsTo ⟨hm₁.1, hM₁reg⟩
  have hE₁crit := hcritmap₁ _ ⟨hm₁.1, hM₁reg⟩ hm₁c
  rw [← hE₁M] at hE₁mem hE₁crit
  have hE₁regT := (supportedRegular_univ_iff (zoneT S Q univ j hj) hG hα _).1 hE₁mem.2
  have hE₁critT := (supportedCritical_univ_iff (zoneT S Q univ j hj) hG _).1 hE₁crit
  -- its transport
  have hX₀crit := P.criticalField_config hG hComplex (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) _ hE₁regT.1 hs hE₁critT
  have hX₀reg := zone_regularField_config S Q hj hComplex P t hE₁regT
  -- `X = r C(B) = X₀^{ũ}`
  have hũG : ∀ x, w (P.inv (x - t)) ∈ G.carrier := fun x => hwG _
  have hXY := P.config_gauge t (zoneEc c B) w
  obtain ⟨hbij₂, -, hcritmap₂, -, -⟩ := hCov (zoneT S Q univ j hj) hTL hRM ((zoneT S Q univ j hj).ef ⁻¹' univ) hcol _ hα hαδ
    (fun cb => layerData (zoneT S Q univ j hj) (P.config t (zoneEc c B)) cb) (fun x => w (P.inv (x - t))) hũG
  have hX₀F : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (P.config t (zoneEc c B)) ∈
      SupportedDataFibre (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (fun cb => layerData (zoneT S Q univ j hj) (P.config t (zoneEc c B)) cb) ∩
        {U | SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) U (Q.P.B₃ * (CM * ‖B‖))} :=
    ⟨(supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).2 fun _ => rfl, (supportedRegular_univ_iff (zoneT S Q univ j hj) hG hα _).2 hX₀reg⟩
  have hXcrit := hcritmap₂ _ hX₀F ((supportedCritical_univ_iff (zoneT S Q univ j hj) hG _).2 hX₀crit)
  rw [← restrictSupport_gauge, ← hXY] at hXcrit
  have hdims : ∀ l, 4 * hS (zoneT S Q univ j hj) + 2 ≤ nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l := hs.dims
  have hconeY : ∀ cb : LBond (zoneT S Q univ j hj), P.ConeIso (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
      ((zoneEc c B).gauge w)
      (fun l => SignedPerm.levelTrans (zoneT S Q univ j hj) l t) cb.1.1 cb.1.2.2 (crd (zoneT S Q univ j hj) cb.1.1 cb.1.2.1) := fun cb =>
    P.coneIso_gauge (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k _ _ w (fun x => G.unitary _ (hwG x)) cb.1.1
      cb.property.1 _ _ (hcone cb)
  -- the data of `X = r(E^w)` and of `E^w`
  have hdata : ∀ y κ, layerData (zoneT S Q univ j hj) (P.config t ((zoneEc c B).gauge w))
      (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneBond S Q hj y κ)) =
      if P.neg κ then (layerData (zoneT S Q univ j hj) ((zoneEc c B).gauge w) (zoneBond S Q hj y κ))⁻¹
      else layerData (zoneT S Q univ j hj) ((zoneEc c B).gauge w) (zoneBond S Q hj y κ) :=
    fun y κ => zone_layerData_config S Q hj hdims P ht _ hconeY y κ
  refine ⟨fun hfib => ?_, fun hfibX => ?_⟩
  · -- the fibre of `X`
    have hXfib : ∀ c', layerData (zoneT S Q univ j hj) (P.config t ((zoneEc c B).gauge w)) c' =
        retainedBackgroundMovedData (zoneV0 S Q univ j hj) B' c' := by
      intro c'
      obtain ⟨c₀, rfl⟩ := (P.lbEquiv (zoneT S Q univ j hj) (zone_isoData S Q hj P ht)).surjective c'
      obtain ⟨y, κ, rfl⟩ : ∃ y κ, c₀ = zoneBond S Q hj y κ := ⟨_, _, eq_zoneBond S Q hj c₀⟩
      rw [P.lbEquiv_apply, hdata, hfib, retainedBackgroundMovedData, retainedBackgroundMovedData, hrel, zoneV0_one]
      by_cases hf : P.neg κ = true
      · simp only [hf, ↓reduceIte, Pi.one_apply, mul_one, smul_neg, expU_neg]
      · simp only [hf, ↓reduceIte, Bool.false_eq_true, Pi.one_apply, mul_one]
    have hXmem := (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).2 hXfib
    have hXreg : SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (P.config t ((zoneEc c B).gauge w)))
        Q.P.aV0 := by
      rw [hXY, restrictSupport_gauge]
      have h := gauge_supported_regular (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) hComplex _ hũG _ hX₀F.2
      exact ⟨h.1, retainedBaseFieldBounds_mono h.2 hαa⟩
    exact (horb B' hB' hB'r).minimum_of_critical _ hXmem hXreg hXcrit
  · -- the fibre of `E^w`
    have hfib : ∀ c', layerData (zoneT S Q univ j hj) ((zoneEc c B).gauge w) c' =
        retainedBackgroundMovedData (zoneV0 S Q univ j hj) B c' := by
      intro c'
      obtain ⟨y, κ, rfl⟩ : ∃ y κ, c' = zoneBond S Q hj y κ := ⟨_, _, eq_zoneBond S Q hj c'⟩
      have h := hdata y κ
      rw [hfibX, retainedBackgroundMovedData, hrel, zoneV0_one] at h
      rw [retainedBackgroundMovedData, zoneV0_one]
      by_cases hf : P.neg κ = true
      · simp only [hf, ↓reduceIte, Pi.one_apply, mul_one, smul_neg, expU_neg] at h ⊢
        exact (inv_inj.1 h).symm
      · simp only [hf, ↓reduceIte, Bool.false_eq_true, Pi.one_apply, mul_one] at h ⊢
        exact h.symm
    have hEmem := (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).2 hfib
    -- `E^w` is regular and critical: the transform of `E` by `w`
    obtain ⟨hbij₃, -, hcritmap₃, -, -⟩ := hCov (zoneT S Q univ j hj) hTL hRM ((zoneT S Q univ j hj).ef ⁻¹' univ) hcol _ hα hαδ
      (fun cb => layerData (zoneT S Q univ j hj) (zoneEc c B) cb) w hwG
    have hE₀F : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (zoneEc c B) ∈
        SupportedDataFibre (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (fun cb => layerData (zoneT S Q univ j hj) (zoneEc c B) cb) ∩
          {U | SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) U (Q.P.B₃ * (CM * ‖B‖))} :=
      ⟨(supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).2 fun _ => rfl, hE₁mem.2⟩
    have hEcrit := hcritmap₃ _ hE₀F hE₁crit
    rw [← restrictSupport_gauge] at hEcrit
    have hEreg : SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneEc c B).gauge w)) Q.P.aV0 := by
      rw [restrictSupport_gauge]
      have h := gauge_supported_regular (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) hComplex _ hwG _ hE₁mem.2
      exact ⟨h.1, retainedBaseFieldBounds_mono h.2 hαa⟩
    exact (horb B hB hBr).minimum_of_critical _ hEmem hEreg hEcrit

/-- **`lem:minimal-sums`(iii), the first statement** (see the module documentation): for real `B` below a radius, the
isometry `r` maps the minimal configurations of `fullSeq S j` for `e^{iB}` into those for `e^{iRB}`, `RB` the transported
data (`isoData`), and every minimal configuration for `e^{iRB}` is the image of a minimal configuration for `e^{iB}`. -/
theorem minimal_sums_iii_map (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ρr : ℝ, 0 < ρr ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj),
      ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) →
        ‖B‖ < min ρr (Q.P.C_d * cubeEps S Q) →
      ∀ r : TorusIsometry S j,
        (∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U →
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _
              (isoData r.P (zoneT S Q univ j hj) (zone_isoData S Q hj r.P r.t_mem) B) ((zoneFullBond S Q hj).symm c')))
            (isometryConfig S r U)) ∧
        ∀ V : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _
              (isoData r.P (zoneT S Q univ j hj) (zone_isoData S Q hj r.P r.t_mem) B) ((zoneFullBond S Q hj).symm c'))) V →
          ∃ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
            MinimalField (fullSeq S j hj) hG Q.P.aV0
              (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U ∧
            isometryConfig S r U = V := by
  classical
  obtain ⟨r₃, hr₃, hZ⟩ := zone_iso_minimal G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃', hr₃', hOrb⟩ := zone_minimal_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃o, hr₃o, hIso⟩ := zone_iso_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨εs, hεs, hSeqU⟩ := zone_seqIso_unif G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨εk, hεk, hConeU⟩ := zone_cone_iso_unif G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min (min (min r₃ r₃') r₃o) (min εs εk),
    lt_min (lt_min (lt_min hr₃ hr₃') hr₃o) (lt_min hεs hεk), ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c B hBl hB r
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    have hP₀' := hP₀
    obtain ⟨-, -, -, h, -⟩ := hP₀'
    rw [e]; exact h.le
  have hSeq := hSeqU S Q hSL hSame hϱb hM hβd hj1 hj c
  have hCone := hConeU S Q hSL hSame hϱb hM hβd hj1 hj c
  have hB0 : ‖B‖ < min (min (min r₃ r₃') r₃o) (min εs εk) := hB.trans_le (min_le_left _ _)
  have hB3 : ‖B‖ < r₃ := hB0.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hB3' : ‖B‖ < r₃' := hB0.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hB3o : ‖B‖ < r₃o := hB0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans_le (min_le_right _ _)
  have hBs : ‖B‖ < min (Q.P.C_d * cubeEps S Q) εs :=
    lt_min hBr (hB0.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hBk : ‖B‖ < min (Q.P.C_d * cubeEps S Q) εk :=
    lt_min hBr (hB0.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  -- the isometry
  obtain ⟨P, hPd⟩ : ∃ P : SignedPerm, P = r.P := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : Site (SequenceAverages.N0 (zoneT S Q univ j hj)), t = r.t := ⟨_, rfl⟩
  have ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j := by rw [htd]; exact r.t_mem
  subst hPd
  -- the transported data
  set RB := isoData (hG := hG) r.P (zoneT S Q univ j hj) (zone_isoData S Q hj r.P ht) B with hRBd
  have hRBe : isoData (hG := hG) r.P (zoneT S Q univ j hj) (zone_isoData S Q hj r.P r.t_mem) B = RB := by
    rw [hRBd]; subst htd; rfl
  rw [hRBe]
  have hRBn : ‖RB‖ ≤ ‖B‖ := norm_isoData_le _ _ _ B
  have hRBl : ∀ cb, (RB cb : Mat) ∈ G.lie := fun cb' => by
    obtain ⟨cb, rfl⟩ := (r.P.lbEquiv (zoneT S Q univ j hj) (zone_isoData S Q hj r.P ht)).surjective cb'
    rw [r.P.lbEquiv_apply, hRBd, isoData_lbImg]
    unfold lbSign
    split_ifs
    · rw [Submodule.coe_smul, neg_one_smul]; exact G.neg_mem_lie (hBl cb)
    · rw [Submodule.coe_smul, one_smul]; exact hBl cb
  have hrel : ∀ y κ, dataL hG _ RB (r.P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r.P ht) (zoneBond S Q hj y κ)) =
      if r.P.neg κ then -dataL hG _ B (zoneBond S Q hj y κ) else dataL hG _ B (zoneBond S Q hj y κ) := fun y κ => by
    rw [hRBd, dataL_apply, isoData_lbImg]
    show ((lbSign r.P (zoneT S Q univ j hj) (zoneBond S Q hj y κ) • B (zoneBond S Q hj y κ) :
      G.lieCSubmodule hG) : Mat) = _
    unfold lbSign
    show (((if r.P.neg κ then (-1 : ℂ) else 1) • B (zoneBond S Q hj y κ) : G.lieCSubmodule hG) : Mat) = _
    split_ifs
    · rw [Submodule.coe_smul, neg_one_smul]; rfl
    · rw [Submodule.coe_smul, one_smul]; rfl
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hBr
  have hRBd' : ‖dataL hG _ RB‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hRBn.trans_lt hBr
  have hZB := hZ S Q hSL hSame hϱb hM hj1 hj c (dataL hG _ B) (dataL hG _ RB) hBl hRBl
    (by rw [norm_dataL]; exact hB3.le) (by rw [norm_dataL]; exact (hRBn.trans_lt hB3).le) hBd hRBd' r.P ht
    (hSeq B hBs r.P ht) (fun cb => (hCone B hBk r.P _).1 cb) hrel
  -- the data in the two forms
  have hdat : ∀ B' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      (fun c' => expU (Complex.I • dataL hG _ B' ((zoneFullBond S Q hj).symm c'))) =
      fun c' => retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B')
        ((zoneFullBond S Q hj).symm c') := fun B' => funext fun c' => by
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
  refine ⟨fun U hU => ?_, fun V hV => ?_⟩
  · -- the image of a minimal configuration
    rw [hdat] at hU ⊢
    have hUz := zone_of_minimalField_full S Q hj haV0 hU
    obtain ⟨w, hwG, hUw⟩ := hOrb S Q hSL hSame hϱb hM hj1 hj c (dataL hG _ B) hBl
      (by rw [norm_dataL]; exact hB3'.le) hBd U hUz
    have hfib : ∀ c', layerData (zoneT S Q univ j hj) ((zoneEc c (dataL hG _ B)).gauge w) c' =
        retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B) c' := by
      rw [← hUw]; exact (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).1 hUz.1
    have hmin := minimalField_full_of_zone S Q hj haV0 ((hZB w hwG).1 hfib)
    have e : isometryConfig S r U = r.P.config t ((zoneEc c (dataL hG _ B)).gauge w) := by
      show r.P.config r.t U = _; rw [← htd, hUw]; rfl
    rw [e]
    exact hmin
  · -- every minimal configuration for `e^{iRB}` is an image
    rw [hdat] at hV
    have hVz := zone_of_minimalField_full S Q hj haV0 hV
    obtain ⟨v, hvG, hVv⟩ := hOrb S Q hSL hSame hϱb hM hj1 hj c (dataL hG _ RB) hRBl
      (by rw [norm_dataL]; exact (hRBn.trans_lt hB3').le) hRBd' V hVz
    obtain ⟨w₁, hw₁G, hw₁⟩ := hIso S Q hSL hSame hϱb hM hj1 hj c (dataL hG _ B) (dataL hG _ RB) hBl hRBl
      (by rw [norm_dataL]; exact hB3o.le) (by rw [norm_dataL]; exact (hRBn.trans_lt hB3o).le) hBd hRBd' r.P ht
      (hSeq B hBs r.P ht) (fun cb => (hCone B hBk r.P _).1 cb) hrel
    have hcfg : zoneEc c (dataL hG _ RB) = (r.P.config t (zoneEc c (dataL hG _ B))).gauge w₁ := by
      have h := congrArg (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)) hw₁
      rw [← restrictSupport_gauge, supportedConfigValue_univ, supportedConfigValue_univ] at h
      exact h
    -- `V = r(E^g)`
    set g : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ :=
      fun x => v (r.P.apply x + t) * w₁ (r.P.apply x + t) with hgd
    have hgG : ∀ x, g x ∈ G.carrier := fun x => G.carrier.mul_mem (hvG _) (hw₁G _)
    have hVg : V = r.P.config t ((zoneEc c (dataL hG _ B)).gauge g) := by
      rw [r.P.config_gauge, hVv, hcfg]
      funext μ x
      simp only [Config.gauge, hgd, SignedPerm.apply_inv', sub_add_cancel, mul_inv_rev, mul_assoc]
    have hfibX : ∀ c', layerData (zoneT S Q univ j hj) (r.P.config t ((zoneEc c (dataL hG _ B)).gauge g)) c' =
        retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ RB) c' := by
      rw [← hVg]; exact (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).1 hVz.1
    refine ⟨(zoneEc c (dataL hG _ B)).gauge g, ?_, ?_⟩
    · rw [hdat]
      exact minimalField_full_of_zone S Q hj haV0 ((hZB g hgG).2 hfibX)
    · show r.P.config r.t _ = V
      rw [← htd, hVg]; rfl

end RetainedSmallField
end CoreLean

end
