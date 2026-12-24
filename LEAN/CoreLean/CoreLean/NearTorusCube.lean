module

public import CoreLean.NearChartOrbit
public import CoreLean.RetainedSupportMinimiserComparison
public import CoreLean.CubeGaugeDef

@[expose] public section

/-! # The configurations of the torus and of the cube are in one orbit

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison", secondly: "By
Proposition `prop:comparison`(i), for the sequence of Definition `def:polarisation` and the minimal sequence of `□₀` of
the order `j`, with the support `□₀`, the restriction of `U_j(e^{iB})` to `□₀` is minimal for its data, hence in the
orbit of `W_j(𝓑(B))` under `𝒢_𝐁` (Theorem `thm:minimiser`(ii) and Theorem `thm:support`), for real `B`".

For small real data `B` of the torus chart and `B''` of the chart of `□₀` whose data `e^{iB''}` are those of the
gauge-fixed torus configuration `C_u(B)` on the layers of `𝐁_j(□₀)`: the restriction of `C_u(B)` to `□₀` is minimal for
these data (`retained_comparison_base_in_orbit`, the domains of the torus sequence being `𝕋`), the gauge-fixed configuration
of the cube chart is minimal for them too, and the orbit property makes them gauge-equivalent; so the configurations
`e^{ia₀𝓗}` of the two charts agree on the bonds of `□₀` up to a gauge transformation with values in `G`
(`torus_cube_orbit`).
* `supportedConfigValue_restrict_all`, `torus_cube_orbit`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- On a support containing all sites the value of the restriction is the configuration. -/
lemma supportedConfigValue_restrict_all (T : SeqDom) {W : Set (Site (SequenceAverages.N0 T))} (hW : ∀ x, x ∈ W)
    (U : Config N (SequenceAverages.N0 T)) : supportedConfigValue T W (restrictSupport T W U) = U := by
  funext i x
  unfold supportedConfigValue
  rw [dite_eq_left_of_eq_true (eq_true (show (i, x) ∈ supportBondSet T W from ⟨hW _, hW _⟩))]
  rfl

open Classical in
/-- **The configurations of the torus and of the cube are in one orbit** (see the module documentation). -/
theorem torus_cube_orbit (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      layerData (zoneT S Q Z j hj) ((zoneE (S := S) c_u B : Config N (SequenceAverages.N0 S)).gauge
        (zoneGauge c_u B)) = retainedBackgroundMovedData (zoneV0 S Q Z j hj) B'' →
    ∃ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B'' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) =
        gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) w
          (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
            (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) := by
  classical
  obtain ⟨r₃, hr₃, hF⟩ := zone_chart_orbit_facts G hG hGc R₀ P₀ hP₀
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c_u c B B'' hB hB'' hBr hB''r hBc hB''c hdata
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hU := isCubeUnion_univ S S.mM (j - 1)
  obtain ⟨αu, huG, -, -, hmu, hcu, -⟩ := hF S Q hSL hSame hϱ hM hj1 hj hU c_u B hB hBr hBc
  obtain ⟨αc, hcG, hαc0, hαca, hmc, hcc, horbc⟩ := hF S Q hSL hSame hϱ hM hj1 hj hZ c B'' hB'' hB''r hB''c
  obtain ⟨hcolU, hRMU, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hU
  obtain ⟨hcolZ, hRMZ, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hW₁ : ∀ x, x ∈ (zoneT S Q univ j hj).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT))) := fun _ => Set.mem_univ _
  -- the torus configuration: critical, with the base bounds, in `G`
  have hbd : WalkLocal.RetainedBaseFieldBounds hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
      ((zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge (zoneGauge c_u B)) Q.P.aV0 := by
    have h := hmu.2.1.2
    erw [supportedConfigValue_restrict_all _ hW₁] at h
    exact h
  have hlinks : ∀ i x, x ∈ bondsOf ((zoneT S Q univ j hj).ef ⁻¹' univ) i →
      ((zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge (zoneGauge c_u B)) i x ∈ G.carrier :=
    fun i x hx => hmu.2.1.1 ⟨(i, x), hx⟩
  -- the comparison of the two sequences
  have hcomp := retained_comparison_base_in_orbit (zoneT S Q univ j hj) (zoneT S Q Z j hj) hG hComplex rfl rfl rfl
    ((zoneT S Q univ j hj).ef ⁻¹' univ) ((zoneT S Q Z j hj).ef ⁻¹' Z)
    ((zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge (zoneGauge c_u B)) hcolU hcolZ hRMU hRMZ
    Q.P.aV0 αc hcu hbd hlinks
  -- the nesting of the domains and of the supports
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
  have hdata' : layerData (zoneT S Q Z j hj)
      ((zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge (zoneGauge c_u B)) =
      retainedBackgroundMovedData (zoneV0 S Q Z j hj) B'' := hdata
  obtain ⟨hminT, -⟩ := hcomp hNest (fun _ _ => Set.mem_univ _) (by rw [hdata']; exact horbc)
  rw [hdata'] at hminT
  -- the orbit at the common data
  have horb2 := horbc
  obtain ⟨U₂, -, -, hiff, hcrit2⟩ := horb2
  obtain ⟨v, hvG, -, hv⟩ := (hiff _).1 ⟨hminT.1, hminT.2.1, hcrit2 _ hminT⟩
  obtain ⟨v', hv'G, -, hv'⟩ := (hiff _).1 ⟨hmc.1, hmc.2.1, hcc⟩
  -- the gauge transformation of the torus chart, on the sites of the cube's sequence
  obtain ⟨gu, hgu⟩ : ∃ gu : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ,
      gu = zoneGauge (Z := univ) c_u B := ⟨_, rfl⟩
  have hguG : ∀ x, gu x ∈ G.carrier := by subst hgu; exact huG
  have hv1 : restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
      ((zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge gu) =
      gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v U₂ := by
    subst hgu; exact hv
  replace hv1 := (restrictSupport_gauge _ _ _ _).symm.trans hv1
  have hv2 : restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
      ((zoneE (S := S) c B'' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge (zoneGauge c B'')) =
      gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v' U₂ := hv'
  replace hv2 := (restrictSupport_gauge _ _ _ _).symm.trans hv2
  refine ⟨(zoneGauge c B'')⁻¹ * (v' * (v⁻¹ * gu)), fun x => ?_, ?_⟩
  · exact G.carrier.mul_mem (G.carrier.inv_mem (hcG x)) (G.carrier.mul_mem (hv'G x)
      (G.carrier.mul_mem (G.carrier.inv_mem (hvG x)) (hguG x)))
  · -- undo the gauge transformation of the cube chart, pass through `U₂`, and apply that of the torus chart
    calc restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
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
          rw [hv2, gaugeSupportedConfig_gaugeSupportedConfig (u := v), inv_mul_cancel, gaugeSupportedConfig_one]
      _ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
            ((zoneGauge c B'')⁻¹ * (v' * (v⁻¹ * gu)))
            (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
              (zoneE (S := S) c_u B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) := by
          rw [← hv1, gaugeSupportedConfig_gaugeSupportedConfig, gaugeSupportedConfig_gaugeSupportedConfig,
            gaugeSupportedConfig_gaugeSupportedConfig, mul_assoc, mul_assoc]

end RetainedSmallField
end CoreLean

end
