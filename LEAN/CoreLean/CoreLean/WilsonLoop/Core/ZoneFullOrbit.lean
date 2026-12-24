module

public import CoreLean.WilsonLoop.Core.ZoneChartOrbit
public import CoreLean.ZoneFull

@[expose] public section

/-!
# The minimal configurations of the full torus sequence form one orbit

Core `thm:minimiser`(ii) says that the minimal configurations of a sequence of domains for given
data form one orbit of the gauge transformations with values in `G` which fix the determining set;
Core `lem:minimal-sums` uses it on the sequence `𝖲_j` with `Ω_1 = ⋯ = Ω_j = 𝕋` (upstream's
`fullSeq`), for the data `e^{iB}` with real `B` near `0`.  Upstream's orbit theorem is stated for
the supported problem on the minimal sequence of the torus (`zoneT`, `zone_setting_facts`), and
upstream passes from that problem to `fullSeq` in one direction only (`minimalField_full_of_zone`).
This file adds the other direction and reads the orbit theorem on `fullSeq`.

## Main statements

* `CoreLean.RetainedSmallField.supportedMinimalField_of_minimalField_full`: a minimal configuration
  of `fullSeq` is a minimal configuration of the supported problem on all the fine sites;
  `minimalField_full_iff_zone`: with upstream's converse, the two notions agree.
* `CoreLean.RetainedSmallField.exists_eq_gauge_of_minimalField_fullSeq`: **two minimal
  configurations of `fullSeq` for the data `e^{iB}` differ by a gauge transformation with values in
  `G` which fixes the determining set**.

## References

* Core `thm:minimiser`(ii), `lem:minimal-sums`.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedGauge WalkLocal
  BlockFormDirichlet RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Converse

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **A minimal configuration of `fullSeq` is a minimal configuration of the supported problem on
all the fine sites** (the converse of upstream's `minimalField_full_of_zone`): the two problems
have the same data, the same regular configurations (`baseBounds_iff_regular`) and the same action
(`supportAction_univ`). -/
theorem supportedMinimalField_of_minimalField_full {α : ℝ} (hα : 0 ≤ α)
    {V : LBond (zoneT S Q univ j hj) → Matˣ}
    {U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))}
    (h : MinimalField (fullSeq S j hj) hG α (fun c' ↦ V ((zoneFullBond S Q hj).symm c')) U) :
    SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) α V
      (restrictSupport (zoneT S Q univ j hj) _ U) := by
  obtain ⟨⟨hU, hd⟩, ⟨-, hR⟩, hmin⟩ := h
  refine ⟨fun c _ ↦ ?_, ⟨fun b ↦ hU b.val.1 b.val.2, ?_⟩, fun U' hU' hR' ↦ ?_⟩
  · rw [supportedConfigValue_univ]
    have := congrFun hd (zoneFullBond S Q hj c)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  · rw [supportedConfigValue_univ]
    exact (baseBounds_iff_regular S Q hj hα U).2 hR
  · set U'' := supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) U'
    have hU'' : restrictSupport (zoneT S Q univ j hj) _ U'' = U' :=
      support_config_restrict (zoneT S Q univ j hj) _ U'
    rw [← hU''] at hR' ⊢
    obtain ⟨hR'G, hR'B⟩ := hR'
    rw [supportedConfigValue_univ] at hR'B
    have hG'' : LatticeKappa.IsGField G U'' := fun μ x ↦ hR'G ⟨(μ, x), ⟨mem_univ _, mem_univ _⟩⟩
    have := hmin U'' ⟨hG'', funext fun c' ↦ ?_⟩
      ⟨hG'', (baseBounds_iff_regular S Q hj hα U'').1 hR'B⟩
    · rwa [supportAction_univ, supportAction_univ]
    · have := hU' ((zoneFullBond S Q hj).symm c') (retainedLayerBonds_univ _ _)
      rw [← hU'', supportedConfigValue_univ] at this
      exact this

/-- **The minimal configurations of `fullSeq` are those of the supported problem on all the fine
sites**: upstream's `minimalField_full_of_zone` and its converse
`supportedMinimalField_of_minimalField_full`. -/
theorem minimalField_full_iff_zone {α : ℝ} (hα : 0 ≤ α) {V : LBond (zoneT S Q univ j hj) → Matˣ}
    {U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))} :
    MinimalField (fullSeq S j hj) hG α (fun c' ↦ V ((zoneFullBond S Q hj).symm c')) U ↔
      SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) α V
        (restrictSupport (zoneT S Q univ j hj) _ U) :=
  ⟨supportedMinimalField_of_minimalField_full S Q hj hα, minimalField_full_of_zone S Q hj hα⟩

end Converse

/-- **Two minimal configurations of `fullSeq` for the data `e^{iB}` differ by a gauge
transformation with values in `G` which fixes the determining set** (Core `thm:minimiser`(ii) on
the sequence `Ω_1 = ⋯ = Ω_j = 𝕋`): for good constants `P₀` there is a number `r₃ > 0` such that,
on every torus `S` with a pair setting `Q` of `prop:polarisation` at `P₀` and at every order
`j ≥ 1`, for every real row `B` on the bonds of the layers with `‖B‖ ≤ r₃`, any two configurations
`X`, `Y` which are minimal for the data `e^{iB}` (upstream's `MinimalField` of `fullSeq`, with the
constant `a^v_0` of `Q`) satisfy `X = Y^w`.

Both are minimal configurations of the supported problem on all the fine sites
(`supportedMinimalField_of_minimalField_full`), hence critical, hence in upstream's orbit
(`exists_retainedSupportedMinimalOrbitAt_zone`). -/
theorem exists_eq_gauge_of_minimalField_fullSeq (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (B : LBond (zoneT S Q univ j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ →
    ∀ X Y : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
      MinimalField (fullSeq S j hj) hG Q.P.aV0
        (fun c' ↦ retainedBackgroundMovedData (zoneV0 S Q univ j hj) B
          ((zoneFullBond S Q hj).symm c')) X →
      MinimalField (fullSeq S j hj) hG Q.P.aV0
        (fun c' ↦ retainedBackgroundMovedData (zoneV0 S Q univ j hj) B
          ((zoneFullBond S Q hj).symm c')) Y →
    ∃ w : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      FixesDetermining (zoneT S Q univ j hj) w ∧ X = Y.gauge w := by
  obtain ⟨r₃, hr₃, hOrb⟩ := exists_retainedSupportedMinimalOrbitAt_zone G hG hGc R₀ P₀ hP₀
  refine ⟨r₃, hr₃, fun S Q hSL hSame hϱ hM j hj1 hj B hB hBr X Y hX hY ↦ ?_⟩
  have haV0 : 0 ≤ Q.P.aV0 := hSame.2.2.2.1 ▸ hP₀.2.2.2.1.le
  obtain ⟨-, U₀, -, -, hiff, hcrit⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj B hB hBr
  have horbit (Z : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))
      (hZ : MinimalField (fullSeq S j hj) hG Q.P.aV0
        (fun c' ↦ retainedBackgroundMovedData (zoneV0 S Q univ j hj) B
          ((zoneFullBond S Q hj).symm c')) Z) :=
    have hZ' := supportedMinimalField_of_minimalField_full S Q hj haV0 hZ
    (hiff _).1 ⟨hZ'.1, hZ'.2.1, hcrit _ hZ'⟩
  obtain ⟨a, haG, haD, ha⟩ := horbit X hX
  obtain ⟨b, hbG, hbD, hb⟩ := horbit Y hY
  refine ⟨a * b⁻¹, fun x ↦ G.carrier.mul_mem (haG x) (G.carrier.inv_mem (hbG x)),
    fun p ↦ by simp [haD p, hbD p], ?_⟩
  have h : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) X =
      restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (Y.gauge (a * b⁻¹)) := by
    rw [restrictSupport_gauge, hb, gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel_right,
      ha]
  simpa only [supportedConfigValue_univ] using
    congrArg (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)) h

end CoreLean.RetainedSmallField
