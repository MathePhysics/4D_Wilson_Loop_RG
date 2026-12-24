module

public import CoreLean.ZoneRegular
public import CoreLean.SupportUniv
public import CoreLean.NearDerivIIIOrbit

@[expose] public section

/-! # The orbit of the transport of a configuration of the polarisation

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii): "`rU_j(e^{iB})` has the data `e^{irB}`; it is
minimal for them …; so it is in the orbit of `U_j(e^{irB})` under `𝒢_𝐁`, by Theorem `thm:minimiser`(ii)".

For real data `B` the configuration `C(B) = (e^{ia₀𝓗(B)})^{u(B)}` of the chart is minimal for `V_B = e^{iB}`, regular with
the constant `B₃C_{MD}‖B‖` and critical (as in `zone_real_orbit`). Its transport `X = r C(B)`:
* is in the fibre of `V_{B'}`, `B'(rc) = ±B(c)` (`zone_layerData_config` at `C(B)`, the cone conditions at `C(B)` being
  those at `e^{ia₀𝓗(B)}`, `coneIso_gauge`);
* is regular with the same constant (`zone_regularField_config`);
* is critical: `e^{ia₀𝓗(B)} = C(B)^{u(B)^{−1}}` is critical (`retained_support_problem_covariance`), so is its transport
  (`criticalField_config`, with the transports of the averaging operators at `e^{ia₀𝓗(B)}`), and so is
  `X = (r e^{ia₀𝓗(B)})^{u(B)∘r^{−1}}` (`config_gauge`, `retained_support_problem_covariance`).
So `X` is in the orbit of `C(B')` (`RetainedSupportedMinimalOrbitAt`), and undoing the gauge transformations
`e^{ia₀𝓗(B')} = (r e^{ia₀𝓗(B)})^w` on all the bonds, `w` with values in `G` (`zone_iso_orbit`).
* `expU_neg`, `zone_iso_orbit`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
lemma expU_neg (X : Mat) : expU (-X) = (expU X)⁻¹ := by
  ext1
  rw [Matrix.coe_units_inv, expU_val, expU_val]
  exact Matrix.exp_neg X

/-- The configuration of the chart, as a configuration of the fine lattice of the minimal sequence of `𝕋`. -/
abbrev zoneEc {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)) :=
  zoneE (S := S) c B

/-- **The transport of a configuration of the polarisation is in the orbit of the configuration of the transported
data** (see the module documentation). -/
theorem zone_iso_orbit (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    ∃ w : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (zoneEc c B') =
        gaugeSupportedConfig (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) w (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (P.config t (zoneEc c B))) := by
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
  intro S Q hSL hSame hϱ hM j hj1 hj c B B' hB hB' hBr hB'r hBc hB'c P t ht hs hcone hrel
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
  obtain ⟨u₂, hu₂, hm₂⟩ := hmin B' hB' hB'c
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
  have hũG : ∀ x, u₁ (P.inv (x - t)) ∈ G.carrier := fun x => hu₁ _
  have hXY := P.config_gauge t (zoneEc c B) u₁
  obtain ⟨hbij₂, -, hcritmap₂, -, -⟩ := hCov (zoneT S Q univ j hj) hTL hRM ((zoneT S Q univ j hj).ef ⁻¹' univ) hcol _ hα hαδ
    (fun cb => layerData (zoneT S Q univ j hj) (P.config t (zoneEc c B)) cb) (fun x => u₁ (P.inv (x - t))) hũG
  have hX₀F : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (P.config t (zoneEc c B)) ∈
      SupportedDataFibre (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (fun cb => layerData (zoneT S Q univ j hj) (P.config t (zoneEc c B)) cb) ∩
        {U | SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) U (Q.P.B₃ * (CM * ‖B‖))} :=
    ⟨(supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).2 fun _ => rfl, (supportedRegular_univ_iff (zoneT S Q univ j hj) hG hα _).2 hX₀reg⟩
  have hXcrit := hcritmap₂ _ hX₀F ((supportedCritical_univ_iff (zoneT S Q univ j hj) hG _).2 hX₀crit)
  rw [← restrictSupport_gauge, ← hXY] at hXcrit
  -- the fibre of `X`
  have hY₁fib := (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).1 hm₁.1
  have hdims : ∀ l, 4 * hS (zoneT S Q univ j hj) + 2 ≤ nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l := hs.dims
  have hconeY : ∀ cb : LBond (zoneT S Q univ j hj), P.ConeIso (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
      ((zoneEc c B).gauge u₁)
      (fun l => SignedPerm.levelTrans (zoneT S Q univ j hj) l t) cb.1.1 cb.1.2.2 (crd (zoneT S Q univ j hj) cb.1.1 cb.1.2.1) := fun cb =>
    P.coneIso_gauge (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k _ _ u₁ (fun x => G.unitary _ (hu₁ x)) cb.1.1
      cb.property.1 _ _ (hcone cb)
  have hXfib : ∀ c', layerData (zoneT S Q univ j hj) (P.config t ((zoneEc c B).gauge u₁)) c' =
      retainedBackgroundMovedData (zoneV0 S Q univ j hj) B' c' := by
    intro c'
    obtain ⟨c₀, rfl⟩ := (P.lbEquiv (zoneT S Q univ j hj) (zone_isoData S Q hj P ht)).surjective c'
    obtain ⟨y, κ, rfl⟩ : ∃ y κ, c₀ = zoneBond S Q hj y κ := ⟨_, _, eq_zoneBond S Q hj c₀⟩
    rw [P.lbEquiv_apply, zone_layerData_config S Q hj hdims P ht _ hconeY,
      hY₁fib, retainedBackgroundMovedData, retainedBackgroundMovedData, hrel, zoneV0_one]
    by_cases hf : P.neg κ = true
    · simp only [hf, ↓reduceIte, Pi.one_apply, mul_one, smul_neg, expU_neg]
    · simp only [hf, ↓reduceIte, Bool.false_eq_true, Pi.one_apply, mul_one]
  have hXmem := (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).2 hXfib
  have hXreg : SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (P.config t ((zoneEc c B).gauge u₁)))
      Q.P.aV0 := by
    rw [hXY, restrictSupport_gauge]
    have h := gauge_supported_regular (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) hComplex _ hũG _ hX₀F.2
    exact ⟨h.1, retainedBaseFieldBounds_mono h.2 hαa⟩
  -- the orbit at `V_{B'}`
  obtain ⟨U₂, -, -, hiff₂, hcrit₂⟩ := horb B' hB' hB'r
  obtain ⟨v, hvG, -, hv⟩ := (hiff₂ _).1 ⟨hXmem, hXreg, hXcrit⟩
  obtain ⟨v', hv'G, -, hv'⟩ := (hiff₂ _).1 ⟨hm₂.1, hm₂.2.1, hcrit₂ _ hm₂⟩
  refine ⟨u₂⁻¹ * (v' * (v⁻¹ * fun x => u₁ (P.inv (x - t)))), fun x => ?_, ?_⟩
  · exact G.carrier.mul_mem (G.carrier.inv_mem (hu₂ x)) (G.carrier.mul_mem (hv'G x)
      (G.carrier.mul_mem (G.carrier.inv_mem (hvG x)) (hũG x)))
  · have hB'M : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (zoneEc c B') =
        gaugeSupportedConfig (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) u₂⁻¹
          (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneEc c B').gauge u₂)) := by
      rw [restrictSupport_gauge, gaugeSupportedConfig_inv_gaugeSupportedConfig]
    have hU₂ := congrArg (gaugeSupportedConfig (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) v⁻¹) hv
    rw [gaugeSupportedConfig_inv_gaugeSupportedConfig] at hU₂
    rw [hB'M, hv', ← hU₂, hXY, restrictSupport_gauge, gaugeSupportedConfig_gaugeSupportedConfig,
      gaugeSupportedConfig_gaugeSupportedConfig, gaugeSupportedConfig_gaugeSupportedConfig]
    simp only [mul_assoc]

end RetainedSmallField
end CoreLean

end
