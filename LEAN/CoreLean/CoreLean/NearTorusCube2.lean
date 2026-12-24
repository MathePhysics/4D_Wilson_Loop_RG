module

public import CoreLean.NearTorusCube

@[expose] public section

/-! # The configurations of the two charts at the data of the torus configuration

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "By Proposition
`prop:comparison`(i), for the sequence of Definition `def:polarisation` and the minimal sequence of `□₀` of the order `j`,
with the support `□₀`, the restriction of `U_j(e^{iB})` to `□₀` is minimal for its data, hence in the orbit of
`W_j(𝓑(B))` under `𝒢_𝐁` (Theorem `thm:minimiser`(ii) and Theorem `thm:support`), for real `B`; the pairs agree on
`X ⊂ □^{∼2}` up to this gauge transformation".

We use the configuration `e^{ia₀𝓗(B)}` of the torus chart itself, whose data on the layers of `□₀` are `e^{iB''}` with
`B'' = 𝓑(B)` (`NearDataMap`), in place of its gauge transform `C(B) = U_j(e^{iB})`. The data matter only on the retained
bonds of the layers of the support: the fibre, the minimal fields, and the orbit property depend on the data there only
(`fibre_congr`, `minimal_congr`, `orbitAt_congr`). For small real `B`, `C(B)` is minimal, critical, and regular with the
constant `B₃C_{MD}‖B‖` for the torus sequence (as in `zone_real_orbit`), so its transform `e^{ia₀𝓗(B)} = C(B)^{u(B)⁻¹}`
is critical and regular there (`retained_support_problem_covariance`); by `retained_comparison_base_in_orbit` its
restriction to `□₀` is minimal for the cube's sequence at its data, which are `e^{iB''}` on the retained bonds, and the
orbit property at `e^{iB''}` makes it gauge-equivalent to the gauge-fixed configuration of the cube chart
(`torus_cube_orbit_data`).
* `fibre_congr`, `minimal_congr`, `orbitAt_congr`, `torus_zoneE_facts`, `torus_cube_orbit_data`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The fibre depends on the data at the retained bonds of the support only. -/
lemma fibre_congr {T : SeqDom} {W : Set (Site (SequenceAverages.N0 T))} {V₁ V₂ : LBond T → Matˣ}
    (h : ∀ c ∈ retainedLayerBonds T (T.ef '' W), V₁ c = V₂ c) :
    SupportedDataFibre T W V₁ = SupportedDataFibre (N := N) T W V₂ :=
  Set.ext fun _ => ⟨fun hU c hc => (hU c hc).trans (h c hc), fun hU c hc => (hU c hc).trans (h c hc).symm⟩

omit [NeZero N] in
lemma minimal_congr {T : SeqDom} {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 T))} {ε : ℝ}
    {V₁ V₂ : LBond T → Matˣ} (h : ∀ c ∈ retainedLayerBonds T (T.ef '' W), V₁ c = V₂ c)
    (U : SupportedConfig T W N) :
    SupportedMinimalField T hG W ε V₁ U ↔ SupportedMinimalField T hG W ε V₂ U := by
  unfold SupportedMinimalField
  rw [fibre_congr h]

omit [NeZero N] in
lemma orbitAt_congr {T : SeqDom} {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 T))} {aV0 α : ℝ}
    {V₁ V₂ : LBond T → Matˣ} (h : ∀ c ∈ retainedLayerBonds T (T.ef '' W), V₁ c = V₂ c) :
    RetainedSupportedMinimalOrbitAt (N := N) hG T W V₁ aV0 α ↔ RetainedSupportedMinimalOrbitAt hG T W V₂ aV0 α := by
  unfold RetainedSupportedMinimalOrbitAt
  simp only [minimal_congr h, fibre_congr h]

open Classical in
/-- **The configuration of the torus chart at small real data**: its restriction is critical for the torus sequence and
regular with a constant proportional to `‖B‖` (see the module documentation). -/
theorem torus_zoneE_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ C * r ≤ P₀.aV0 ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c_u : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r → ‖B‖ < Q.P.C_d * cubeEps S Q →
      SupportedCriticalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
          (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))) ∧
      SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
          (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))) (C * ‖B‖) := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  obtain ⟨δc, hδc, hCov⟩ := retained_support_problem_covariance hG hGc hconn R₀.L R₀.three_le_L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  have hB₃0 : 0 < P₀.B₃ := lt_of_lt_of_le one_pos hB₃
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min rM (min (P₀.aV1 / CM) (min (δc / (P₀.B₃ * CM))
      (P₀.aV0 / (P₀.B₃ * CM)))) := ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by
    rw [hr₃d]
    exact lt_min hrM (lt_min (div_pos haV1 hCM) (lt_min (div_pos hδc (by positivity))
      (div_pos haV0 (by positivity))))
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
  refine ⟨r₃, P₀.B₃ * CM, hr₃, by positivity, by rw [mul_assoc]; exact hr₃a, ?_⟩
  intro S Q hSL hSame hϱ hM j hj1 hj c_u B hB hBr hBc
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have hU := isCubeUnion_univ S S.mM (j - 1)
  -- the torus sequence: the orbit at the moved data, with the small constant
  obtain ⟨hcolU, hRMU, -, -, hWideU, -, -, -, -, -, -, -, hOrbU⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hU
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hU
  have hTL : (zoneT S Q univ j hj).L = R₀.L := hSL
  obtain ⟨hG', hreg⟩ := hMD (zoneT S Q univ j hj) hTL hRMU univ hWideU (zoneV0 S Q univ j hj) ‖B‖ (norm_nonneg _)
    (hBr.trans hr₃M) (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
  have horbU := hOrbU _ _ (by positivity) (by rw [e_aV1]; exact (mul_le_mul_of_nonneg_left hBr hCM.le).trans hr₃V1)
    hG' hreg
  -- the gauge-fixed configuration of the torus chart
  obtain ⟨-, -, hAll⟩ := c_u.move
  obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBc (fun cb => G.lie_subset_lieC (hB cb))
  obtain ⟨-, hu, -, hm⟩ := hreal hB
  have hu' : ∀ x, zoneGauge c_u B x ∈ G.carrier := hu
  obtain ⟨M, hMdef⟩ : ∃ M, M = restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
      ((zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge (zoneGauge c_u B)) :=
    ⟨_, rfl⟩
  have hm' : SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
      (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) M := by rw [hMdef]; exact hm
  have horbU2 := horbU
  obtain ⟨U₁, hU₁reg, -, hiff₁, hcrit₁⟩ := horbU2
  obtain ⟨v₁, hv₁G, -, hv₁⟩ := (hiff₁ M).1 ⟨hm'.1, hm'.2.1, hcrit₁ M hm'⟩
  have hMreg : SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) M
      (Q.P.B₃ * (CM * ‖B‖)) := by
    rw [hv₁]; exact gauge_supported_regular (zoneT S Q univ j hj) hG _ hComplex v₁ hv₁G U₁ hU₁reg
  have hα : 0 ≤ Q.P.B₃ * (CM * ‖B‖) := by rw [e_B₃]; positivity
  have hαr : Q.P.B₃ * (CM * ‖B‖) ≤ P₀.B₃ * (CM * r₃) := by
    rw [e_B₃]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr hCM.le) hB₃0.le
  -- its transform by `u(B)⁻¹`, the restriction of `e^{ia₀𝓗(B)}`: critical and regular
  have hgG : ∀ x, (zoneGauge c_u B)⁻¹ x ∈ G.carrier := fun x => G.carrier.inv_mem (hu' x)
  obtain ⟨hbij, -, hcritmap, -, -⟩ := hCov (zoneT S Q univ j hj) hTL hRMU ((zoneT S Q univ j hj).ef ⁻¹' univ) hcolU _
    hα (hαr.trans hr₃δ) (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) _ hgG
  have hXmem := hbij.mapsTo ⟨hm'.1, hMreg⟩
  have hXcrit := hcritmap M ⟨hm'.1, hMreg⟩ (hcrit₁ M hm')
  have hX : gaugeSupportedConfig (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (zoneGauge c_u B)⁻¹ M =
      restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) := by
    rw [hMdef]
    refine (congrArg _ (restrictSupport_gauge (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) (zoneGauge c_u B))).trans ?_
    rw [gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel, gaugeSupportedConfig_one]
  rw [hX] at hXmem hXcrit
  refine ⟨hXcrit, ?_⟩
  have e : Q.P.B₃ * (CM * ‖B‖) = P₀.B₃ * CM * ‖B‖ := by rw [e_B₃, mul_assoc]
  rw [← e]
  exact hXmem.2

open Classical in
/-- **The configurations of the two charts at the data of the torus configuration are in one orbit** (see the module
documentation). -/
theorem torus_cube_orbit_data (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₄ : ℝ, 0 < r₄ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c_u : ZoneChart S Q univ j hj) (c : ZoneChart S Q Z j hj)
      (B : LBond (zoneT S Q univ j hj) → Mat) (B'' : LBond (zoneT S Q Z j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → (∀ cb, B'' cb ∈ G.lie) → ‖B‖ ≤ r₄ → ‖B''‖ ≤ r₄ →
      ‖B‖ < Q.P.C_d * cubeEps S Q → ‖B''‖ < Q.P.C_d * cubeEps S Q →
      (∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
        layerData (zoneT S Q Z j hj) (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb =
          retainedBackgroundMovedData (zoneV0 S Q Z j hj) B'' cb) →
    ∃ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B'' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) =
        gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) w
          (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
            (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) := by
  classical
  obtain ⟨rZ, CZ, hrZ, hCZ, hCZa, hZE⟩ := torus_zoneE_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃', hr₃', hF⟩ := zone_chart_orbit_facts G hG hGc R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min rZ r₃', lt_min hrZ hr₃', ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c_u c B B'' hB hB'' hBr hB''r hBc hB''c hdata
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have hr₃F : min rZ r₃' ≤ r₃' := min_le_right _ _
  have hU := isCubeUnion_univ S S.mM (j - 1)
  obtain ⟨hcolU, hRMU, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hU
  -- the configuration of the torus chart: critical and regular for the torus sequence
  obtain ⟨hXcrit, hXreg⟩ := hZE S Q hSL hSame hϱ hM hj1 hj c_u B hB (hBr.trans (min_le_left _ _)) hBc
  have hW₁ : ∀ x, x ∈ (zoneT S Q univ j hj).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT))) := fun _ => Set.mem_univ _
  have hbd : WalkLocal.RetainedBaseFieldBounds hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) Q.P.aV0 := by
    have hle : CZ * ‖B‖ ≤ Q.P.aV0 := by
      rw [e_aV0]; exact (mul_le_mul_of_nonneg_left (hBr.trans (min_le_left _ _)) hCZ).trans hCZa
    have h := retainedBaseFieldBounds_mono hXreg.2 hle
    erw [supportedConfigValue_restrict_all _ hW₁] at h
    exact h
  have hlinks : ∀ i x, x ∈ bondsOf ((zoneT S Q univ j hj).ef ⁻¹' univ) i →
      (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) i x ∈ G.carrier :=
    fun i x hx => hXreg.1 ⟨(i, x), hx⟩
  -- the cube chart
  obtain ⟨αc, hcG, -, -, hmc, hcc, horbc⟩ := hF S Q hSL hSame hϱ hM hj1 hj hZ c B'' hB'' (hB''r.trans hr₃F) hB''c
  obtain ⟨hcolZ, hRMZ, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  -- the comparison of the two sequences
  have hcomp := retained_comparison_base_in_orbit (zoneT S Q univ j hj) (zoneT S Q Z j hj) hG hComplex rfl rfl rfl
    ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneT S Q Z j hj).ef ⁻¹' Z)
    (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) hcolU hcolZ hRMU hRMZ
    Q.P.aV0 αc hXcrit hbd hlinks
  have hNest : ∀ (j' : ℕ) (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))),
      (zoneT S Q Z j hj).ef x ∈ (zoneT S Q Z j hj).Ω j' →
        (zoneT S Q univ j hj).ef x ∈ (zoneT S Q univ j hj).Ω j' := fun j' x hx => by
    show _ ∈ (if j' ≤ j then minimalDomain S Q.P.m₁ Q.mc univ j' else ∅)
    by_cases hj' : j' ≤ j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj'), minimalDomain_univ]; trivial
    · exfalso
      have h : (zoneT S Q Z j hj).ef x ∈ (if j' ≤ j then minimalDomain S Q.P.m₁ Q.mc Z j' else ∅) := hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false hj')] at h
      exact h
  obtain ⟨hminT, -⟩ := hcomp hNest (fun _ _ => Set.mem_univ _) ((orbitAt_congr hdata).2 horbc)
  rw [minimal_congr hdata] at hminT
  -- the orbit at `e^{iB''}`
  have horb2 := horbc
  obtain ⟨U₂, -, -, hiff, hcrit2⟩ := horb2
  obtain ⟨v, hvG, -, hv⟩ := (hiff _).1 ⟨hminT.1, hminT.2.1, hcrit2 _ hminT⟩
  obtain ⟨v', hv'G, -, hv'⟩ := (hiff _).1 ⟨hmc.1, hmc.2.1, hcc⟩
  replace hv' := (restrictSupport_gauge _ _ _ _).symm.trans hv'
  refine ⟨(zoneGauge c B'')⁻¹ * (v' * v⁻¹), fun x => ?_, ?_⟩
  · exact G.carrier.mul_mem (G.carrier.inv_mem (hcG x)) (G.carrier.mul_mem (hv'G x) (G.carrier.inv_mem (hvG x)))
  · calc restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B'' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))
        = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneGauge c B'')⁻¹
            (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneGauge c B'')
              (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
                (zoneE (S := S) c B'' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))) := by
          rw [gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel, gaugeSupportedConfig_one]
      _ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneGauge c B'')⁻¹
            (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v'
              (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v⁻¹
                (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v U₂))) := by
          rw [hv', gaugeSupportedConfig_gaugeSupportedConfig (u := v), inv_mul_cancel, gaugeSupportedConfig_one]
      _ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((zoneGauge c B'')⁻¹ * (v' * v⁻¹))
            (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
              (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) := by
          rw [← hv, gaugeSupportedConfig_gaugeSupportedConfig, gaugeSupportedConfig_gaugeSupportedConfig, mul_assoc]

end RetainedSmallField
end CoreLean

end
