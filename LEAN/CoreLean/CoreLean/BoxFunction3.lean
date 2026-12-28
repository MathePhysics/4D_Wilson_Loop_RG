module

public import CoreLean.NearDerivatives
public import CoreLean.BoxFunction1
public import CoreLean.NearTorusCube2

@[expose] public section

/-! # `lem:box-function`(ii): a critical configuration which is small on `Z` is in the orbit of the chart

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-function`(ii): "Let `U|_Z` be small in the gauge `v` … The data
`e^{iB_v}` is regular with the constant `ε_*` … So is its transform by `v^{−1}`, the data of `U` on the layers of
`𝐁_j(Z)` (Lemma `lem:problem-covariance`), and Theorem `thm:background-field` holds with the constant `ε_*`. The domains
of `𝖲_j` satisfy `Ω_i(Z) ⊂ Z ⊂ Ω_j ⊂ Ω_i` for `i ⩽ j` and are empty for `i > j`. By Proposition `prop:comparison`(i), and
by its last statement when the sequence has a support, `U|_Z` is a minimal configuration of `𝖲_j` for its data, in
`𝔘_Z(a^v_0)`. Its transform by `v` is therefore a critical configuration in `𝔘_Z(a^v_0)` for the data `e^{iB_v}`, as
`W^Z_j(B_v)` is, and by Theorem `thm:minimiser`(ii) on the support `Z` the two differ by a gauge transformation of
`𝒢_𝐁`. Hence `U|_Z` and `e^{ia₀𝓗(B_v)} = W^Z_j(B_v)^{w^{−1}}` … are transforms of each other by a gauge transformation of
the sites of `Z` with values in `G`."

The outer sequence `S'` is any sequence on the same lattice (`L`, `k`, `m_T` equal), with a support `W₁` (the torus for
`W₁ = univ`), and `U` is critical on `W₁` and in `𝔘_{W₁}(a^v_0)` (`RetainedBaseFieldBounds`, the links in `G`). The
hypothesis `Z ⊂ Ω_j` and `Z ⊂ W₁` are read through the identification of the two lattices.

The data `e^{iB_v}` lie in `G` and are regular with the constant `C_{MD}‖B_v‖`
(`retained_background_moved_supported_regular`); so is their transform `V₀` by `v^{−1}` (`SupportedRegularData.gauge`),
which is the data of `U` (`layerData_gauge`, `gaugeLayerData_inv`), and the orbit statement holds at `V₀` with the
constant `B₃C_{MD}‖B_v‖` (`zone_setting_facts`). The comparison (`retained_comparison_base_in_orbit`) makes `U|_Z` minimal
for `V₀` and regular with that constant; for `‖B_v‖ ⩽ r_B` this is below the threshold of
`retained_support_problem_covariance`, so that `(U|_Z)^v` is critical, regular, and in the fibre of `e^{iB_v}`, and it
lies in the orbit at `e^{iB_v}`, which contains the minimiser `(e^{ia₀𝓗(B_v)})^{u}` of the chart
(`zone_chart_orbit_facts`).

* `nest_of_sub`: the nesting of the domains from `Z ⊂ Ω_j`;
* `box_orbit`: `e^{ia₀𝓗(B_v)} = (U|_Z)^w` on the bonds of `Z`, `w` with values in `G`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The domains of `𝖲_j` are nested in those of a sequence with `Z ⊂ Ω_j`**: `Ω_i(Z) ⊂ Z ⊂ Ω_j ⊂ Ω_i` for `1 ⩽ i ⩽ j`,
`Ω_0(Z) = 𝕋 = Ω_0`, and `Ω_i(Z) = ∅` for `i > j`. -/
lemma nest_of_sub {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (S' : SeqDom) (hL : S'.L = (zoneT S Q Z j hj).L) (hk : S'.k = (zoneT S Q Z j hj).k)
    (hm : S'.mT = (zoneT S Q Z j hj).mT)
    (hZΩ : ∀ x : Site (SequenceAverages.N0 S'),
      (zoneT S Q Z j hj).ef (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ x) ∈ Z →
        S'.ef x ∈ S'.Ω j) :
    ∀ (j' : ℕ) (x : Site (SequenceAverages.N0 S')),
      (zoneT S Q Z j hj).ef (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ x) ∈
        (zoneT S Q Z j hj).Ω j' → S'.ef x ∈ S'.Ω j' := by
  intro j' x hx
  rcases Nat.eq_zero_or_pos j' with h0 | hpos
  · subst h0; rw [S'.Ω_zero]; exact mem_univ _
  by_cases hj' : j' ≤ j
  · have h : (zoneT S Q Z j hj).ef (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ x) ∈
        (if j' ≤ j then minimalDomain S Q.P.m₁ Q.mc Z j' else ∅) := hx
    rw [ite_eq_left_of_eq_true _ _ (eq_true hj')] at h
    exact S'.Ω_anti hj' (hZΩ x (CoreLean.RetainedSmallField.minimalDomain_subset_X S Q.P.m₁ Q.mc Z j' hpos h))
  · exfalso
    have h : (zoneT S Q Z j hj).ef (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ x) ∈
        (if j' ≤ j then minimalDomain S Q.P.m₁ Q.mc Z j' else ∅) := hx
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj')] at h
    exact h

open Classical in
/-- **A critical configuration which is small on `Z` is a gauge transform of the configuration of the chart** on the
bonds of `Z` (see the module documentation). -/
theorem box_orbit (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ rB : ℝ, 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j hj) (S' : SeqDom) (hL : S'.L = (zoneT S Q Z j hj).L) (hk : S'.k = (zoneT S Q Z j hj).k)
      (hm : S'.mT = (zoneT S Q Z j hj).mT) (W₁ : Set (Site (SequenceAverages.N0 S')))
      (U : Config N (SequenceAverages.N0 S')),
      SupportCollar S' W₁ → 2 * S'.L ≤ S'.R * S'.L ^ S'.mM →
      SupportedCriticalField S' hG W₁ (restrictSupport S' W₁ U) → RetainedBaseFieldBounds hG W₁ U Q.P.aV0 →
      (∀ i x, x ∈ bondsOf W₁ i → U i x ∈ G.carrier) →
      (∀ x : Site (SequenceAverages.N0 S'),
        (zoneT S Q Z j hj).ef (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ x) ∈ Z →
          S'.ef x ∈ S'.Ω j) →
      (∀ x : Site (SequenceAverages.N0 (zoneT S Q Z j hj)), (zoneT S Q Z j hj).ef x ∈ Z →
        ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm).symm ▸ x :
          Site (SequenceAverages.N0 S')) ∈ W₁) →
    ∀ (v : Site (SequenceAverages.N0 S) → Matˣ) (B : LBond (zoneT S Q Z j hj) → Mat),
      SmallInGauge Q Z j hj rB (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ U) v B →
      ‖B‖ < Q.P.C_d * cubeEps S Q →
    ∃ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) =
        gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) w
          (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
            (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ U)) := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  obtain ⟨δc, hδc, hCov⟩ := retained_support_problem_covariance hG hGc hconn R₀.L R₀.three_le_L
  obtain ⟨r₃F, hr₃F, hF⟩ := zone_chart_orbit_facts G hG hGc R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  have hB₃0 : 0 < P₀.B₃ := lt_of_lt_of_le one_pos hB₃
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min (min rM r₃F)
      (min (P₀.aV1 / CM) (min (δc / (P₀.B₃ * CM)) (P₀.aV0 / (P₀.B₃ * CM)))) := ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by
    rw [hr₃d]
    exact lt_min (lt_min hrM hr₃F)
      (lt_min (div_pos haV1 hCM) (lt_min (div_pos hδc (by positivity)) (div_pos haV0 (by positivity))))
  have hr₃M : r₃ ≤ rM := by rw [hr₃d]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr₃F' : r₃ ≤ r₃F := by rw [hr₃d]; exact (min_le_left _ _).trans (min_le_right _ _)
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
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c S' hL hk hm W₁ U hW₁ hRM₁ hCrit hBounds hLinks hZΩ hSub v B hsmall hBc
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  obtain ⟨hvG, hBl, hBr, hdata⟩ := hsmall
  have hBr' : ‖B‖ ≤ r₃ := hBr.le
  obtain ⟨hcol, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hTL : (zoneT S Q Z j hj).L = R₀.L := hSL
  have hV0 := zoneV0_one (G := G) (hG := hG) S Q Z hj
  -- the data `e^{iB}` and their transform `V₀` by `v^{−1}`, the data of `U`
  obtain ⟨hVBG, hVBreg⟩ := hMD (zoneT S Q Z j hj) hTL hRM Z hWide (zoneV0 S Q Z j hj) ‖B‖ (norm_nonneg _) (hBr'.trans hr₃M)
    (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hBl
  have hgV : ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)), gaugeLayerData (zoneT S Q Z j hj) (layerData (zoneT S Q Z j hj) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) v cb = (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B) cb := by
    intro cb hcb
    rw [← congrFun (layerData_gauge (zoneT S Q Z j hj) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) v) cb, hV0]
    show layerData (zoneT S Q Z j hj) (((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge v) cb = expU (Complex.I • B cb) * 1
    rw [mul_one]
    exact hdata cb hcb
  have hV₀ : ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)), gaugeLayerData (zoneT S Q Z j hj) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B) (fun x => (v x)⁻¹) cb = layerData (zoneT S Q Z j hj) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb := by
    intro cb hcb
    have e := hgV cb hcb
    unfold gaugeLayerData at e ⊢
    rw [← e]
    group
  have hvinv : ∀ x, (v x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hvG x)
  have hV₀G : ∀ cb, gaugeLayerData (zoneT S Q Z j hj) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B) (fun x => (v x)⁻¹) cb ∈ G.carrier := fun cb =>
    G.carrier.mul_mem (G.carrier.mul_mem (hvinv _) (hVBG cb)) (G.carrier.inv_mem (hvinv _))
  have hV₀reg : SupportedRegularData (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (gaugeLayerData (zoneT S Q Z j hj) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B) (fun x => (v x)⁻¹)) (CM * ‖B‖) :=
    hVBreg.gauge (zoneT S Q Z j hj) hRM _ hvinv
  -- the orbit at `V₀`
  have hε : 0 ≤ CM * ‖B‖ := by positivity
  have hεa : CM * ‖B‖ ≤ Q.P.aV1 := by
    rw [e_aV1]; exact (mul_le_mul_of_nonneg_left hBr' hCM.le).trans hr₃V1
  have hOrb₀ := (orbitAt_congr hV₀).1 (hOrbC _ (CM * ‖B‖) hε hεa hV₀G hV₀reg)
  -- the comparison: `U|_Z` is minimal for `V₀` and regular with the constant `B₃C_{MD}‖B‖`
  have hcmp := retained_comparison_base_in_orbit S' (zoneT S Q Z j hj) hG hComplex hL hk hm W₁ ((zoneT S Q Z j hj).ef ⁻¹' Z) U hW₁ hcol hRM₁ hRM Q.P.aV0
    (Q.P.B₃ * (CM * ‖B‖)) hCrit hBounds hLinks (nest_of_sub S Q Z hj S' hL hk hm hZΩ) hSub hOrb₀
  obtain ⟨hmin₀, hreg₀⟩ := hcmp
  have hcrit₀ : SupportedCriticalField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) := hOrb₀.choose_spec.2.2.2 (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) hmin₀
  -- its transform by `v` is critical, regular, and in the fibre of `e^{iB}`
  have hα : 0 ≤ Q.P.B₃ * (CM * ‖B‖) := by rw [e_B₃]; positivity
  have hαr : Q.P.B₃ * (CM * ‖B‖) ≤ P₀.B₃ * (CM * r₃) := by
    rw [e_B₃]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr' hCM.le) hB₃0.le
  obtain ⟨hbij, -, hcritmap, -, -⟩ := hCov (zoneT S Q Z j hj) hTL hRM ((zoneT S Q Z j hj).ef ⁻¹' Z) hcol _ hα (hαr.trans hr₃δ) (layerData (zoneT S Q Z j hj) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) v hvG
  have hXmem := hbij.mapsTo ⟨hmin₀.1, hreg₀⟩
  have hXcrit := hcritmap (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) ⟨hmin₀.1, hreg₀⟩ hcrit₀
  replace hXmem : gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) ∈
      SupportedDataFibre (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B) ∩
        {X | SupportedRegularField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) X (Q.P.B₃ * (CM * ‖B‖))} :=
    ⟨(fibre_congr hgV) ▸ hXmem.1, hXmem.2⟩
  have hXreg : SupportedRegularField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))) Q.P.aV0 :=
    ⟨hXmem.2.1, retainedBaseFieldBounds_mono hXmem.2.2 (by rw [e_aV0]; exact hαr.trans hr₃a)⟩
  -- the orbit at `e^{iB}`, which contains the minimiser of the chart
  obtain ⟨αc, hcG, -, -, hmc, hcc, horbc⟩ := hF S Q hSL hSame hϱ hM hj1 hj hZ c B hBl (hBr'.trans hr₃F') hBc
  obtain ⟨U₂, -, -, hiff, -⟩ := horbc
  obtain ⟨v₁, hv₁G, -, hv₁⟩ := (hiff (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))))).1 ⟨hXmem.1, hXreg, hXcrit⟩
  obtain ⟨v₂, hv₂G, -, hv₂⟩ := (hiff _).1 ⟨hmc.1, hmc.2.1, hcc⟩
  replace hv₂ := (restrictSupport_gauge _ _ _ _).symm.trans hv₂
  refine ⟨(zoneGauge c B)⁻¹ * (v₂ * v₁⁻¹ * @id (Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ) v), fun x => ?_, ?_⟩
  · exact G.carrier.mul_mem (G.carrier.inv_mem (hcG x))
      (G.carrier.mul_mem (G.carrier.mul_mem (hv₂G x) (G.carrier.inv_mem (hv₁G x))) (hvG x))
  · have hU₂ : U₂ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v₁⁻¹ (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))) := by
      rw [hv₁, gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel, gaugeSupportedConfig_one]
    calc restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))
        = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneGauge c B)⁻¹ (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneGauge c B)
            (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))) := by
          rw [gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel, gaugeSupportedConfig_one]
      _ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneGauge c B)⁻¹ (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v₂ U₂) := by
          rw [hv₂]
      _ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((zoneGauge c B)⁻¹ * (v₂ * v₁⁻¹ * @id (Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ) v)) (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm) ▸ U : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) := by
          rw [hU₂, gaugeSupportedConfig_gaugeSupportedConfig, gaugeSupportedConfig_gaugeSupportedConfig]
          refine (gaugeSupportedConfig_gaugeSupportedConfig _ _ _).trans ?_
          congr 1
          funext x
          change (zoneGauge c B x)⁻¹ * v₂ x * (v₁ x)⁻¹ * v x = (zoneGauge c B x)⁻¹ * (v₂ x * (v₁ x)⁻¹ * v x)
          group

end RetainedSmallField
end CoreLean

end
