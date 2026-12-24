module

public import CoreLean.ZoneSelf

@[expose] public section

/-!
# The regular critical configurations of the data `e^{iB}` and the chart at the trivial pair

Core `thm:background-field`(iii) parametrises the minimal configuration of the moved data
`e^{iB}` near the trivial pair by the chart `U_j(e^{iB}) = (e^{ia₀ℋ(B)})^{w_B}`; Core
`thm:minimiser`(ii) says that the regular critical configurations of the data form one orbit of the
gauge transformations with values in `G`.  Upstream's chart (`ZoneChart`, on the minimal sequence
`zoneT S Q univ j` of the torus) gives `e^{ia₀ℋ(B)}` as `zoneE c B`, and its orbits are upstream's
`RetainedSupportedMinimalOrbitAt` (`zone_setting_facts`).  Upstream reads them together three times
(`cover_orbit`, `zone_iso_orbit`, `zone_real_orbit`), each time for a particular configuration.
This file states the general fact once: for real data `B` near `0`, every configuration with the
data `e^{iB}` on the minimal sequence of the torus which is regular with the constant `a^v_0` and
critical is the transform of `zoneE c B` by a gauge transformation with values in `G`.

## Main statements

* `CoreLean.RetainedSmallField.exists_retainedSupportedMinimalOrbitAt_zone`: **the orbit of the data
  `e^{iB}`** on the minimal sequence of the torus, for real `B` near `0`.
* `CoreLean.RetainedSmallField.exists_eq_gauge_zoneE`: **the regular critical configurations of the
  data `e^{iB}` are the gauge transforms of `e^{ia₀ℋ(B)}`**.

## Implementation notes

The statement is about upstream's objects only, in the variational problem of the torus
(`DataFibre`, `RegularField`, `CriticalField`) rather than in the supported problem on all the fine
sites (upstream's `SupportUniv` passes between the two).  The number `r₃` is upstream's, as in
`cover_orbit`: it keeps the data in the domain of upstream's orbit theorem.

## References

* Core `thm:background-field`(iii), `thm:minimiser`(ii), `def:polarisation`.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedGauge WalkLocal

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The orbit of the data `e^{iB}` on the minimal sequence of the torus** (Core
`thm:minimiser`(ii) at the trivial pair): for good constants `P₀` there is a number `r₃ > 0` such
that, on every torus `S` with a pair setting `Q` of `prop:polarisation` at `P₀` and at every order
`j ≥ 1`, for every real row `B` on the bonds of the layers with `‖B‖ ≤ r₃`, the regular critical
configurations of the supported problem on all the fine sites with the data `e^{iB}` form one orbit
of the gauge transformations with values in `G` which fix the determining set, and its minimal
configurations are critical (upstream's `RetainedSupportedMinimalOrbitAt`, from
`zone_setting_facts`; the data `e^{iB}` are regular by
`retained_background_moved_supported_regular`).  The number `α` is the constant with which the
configuration of the orbit given by upstream is regular (`B₃ ε` for data regular with the
constant `ε`); the statements below do not use it. -/
theorem exists_retainedSupportedMinimalOrbitAt_zone (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (B : LBond (zoneT S Q univ j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ →
    ∃ α : ℝ, RetainedSupportedMinimalOrbitAt hG (zoneT S Q univ j hj)
      ((zoneT S Q univ j hj).ef ⁻¹' univ) (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B)
      Q.P.aV0 α := by
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, haV1, -, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  refine ⟨min rM (P₀.aV1 / CM), lt_min hrM (div_pos haV1 hCM),
    fun S Q hSL hSame hϱ hM j hj1 hj B hB hBr ↦ ?_⟩
  obtain ⟨-, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj (isCubeUnion_univ S S.mM (j - 1))
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj
    (isCubeUnion_univ S S.mM (j - 1))
  obtain ⟨hG', hreg⟩ := hMD (zoneT S Q univ j hj) hSL hRM univ hWide (zoneV0 S Q univ j hj) ‖B‖
    (norm_nonneg _) (hBr.trans (min_le_left _ _)) (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
  refine ⟨_, hOrbC _ _ (by positivity) ?_ hG' hreg⟩
  rw [show Q.P.aV1 = P₀.aV1 from hSame.2.2.2.2.1]
  have h := hBr.trans (min_le_right _ _)
  rw [le_div_iff₀ hCM] at h
  linarith

/-- **The regular critical configurations of the data `e^{iB}` are the gauge transforms of the
configuration of the chart** (Core `thm:minimiser`(ii) with `thm:background-field`(iii) at the
trivial pair): for good constants `P₀` there is a number `r₃ > 0` such that, on every torus `S`
with a pair setting `Q` of `prop:polarisation` at `P₀` and a chart `c` at the trivial pair of the
order `j ≥ 1`, for every real row `B` on the bonds of the layers with `‖B‖ ≤ r₃` in the domain of
the chart, every configuration `X` of the minimal sequence of the torus with the data `e^{iB}`
which is regular with the constant `a^v_0` and critical is `(e^{ia₀ℋ(B)})^w` (`zoneE c B`) for a
gauge transformation `w` with values in `G`.

The configuration `C(B) = (e^{ia₀ℋ(B)})^{u(B)}` of the chart is minimal for the data
(`ZoneChart.move`), so it lies in the orbit of upstream's `RetainedSupportedMinimalOrbitAt`, and so
does `X`; the two transformations combine. -/
theorem exists_eq_gauge_zoneE (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj)
      (B : LBond (zoneT S Q univ j hj) → Mat), (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ →
      ‖B‖ < Q.P.C_d * cubeEps S Q →
    ∀ X : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
      X ∈ DataFibre (zoneT S Q univ j hj) G
        (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) →
      RegularField (zoneT S Q univ j hj) hG X Q.P.aV0 → CriticalField (zoneT S Q univ j hj) hG X →
    ∃ w : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      X = (zoneEc c B).gauge w := by
  obtain ⟨r₃, hr₃, hOrb⟩ := exists_retainedSupportedMinimalOrbitAt_zone G hG hGc R₀ P₀ hP₀
  have haV0 : 0 < P₀.aV0 := hP₀.2.2.2.1
  refine ⟨r₃, hr₃, fun S Q hSL hSame hϱ hM j hj1 hj c B hB hBr hBc X hXF hXR hXC ↦ ?_⟩
  -- the orbit of the regular critical configurations of the data `e^{iB}`
  obtain ⟨-, U₀, -, -, hiff, hcrit⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj B hB hBr
  -- the configuration `C(B) = (e^{ia₀ℋ(B)})^{u(B)}` of the chart is minimal for the data
  obtain ⟨hm, hu⟩ : SupportedMinimalField (zoneT S Q univ j hj) hG
      ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
      (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B)
      (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        ((zoneEc c B).gauge (zoneU S Q hj c B))) ∧
      ∀ x, zoneU S Q hj c B x ∈ G.carrier := by
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBc fun cb ↦ G.lie_subset_lieC (hB cb)
    obtain ⟨-, hu, -, hm⟩ := hreal hB
    exact ⟨hm, hu⟩
  obtain ⟨v, hvG, -, hv⟩ := (hiff _).1 ⟨hm.1, hm.2.1, hcrit _ hm⟩
  -- so is `X`
  have hQaV0 : 0 ≤ Q.P.aV0 := by rw [show Q.P.aV0 = P₀.aV0 from hSame.2.2.2.1]; exact haV0.le
  obtain ⟨v', hv'G, -, hv'⟩ :=
    (hiff (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) X)).1
    ⟨(supportedFibre_univ_iff (zoneT S Q univ j hj) _ X).2 fun c ↦ congrFun hXF.2 c,
      (supportedRegular_univ_iff (zoneT S Q univ j hj) hG hQaV0 X).2 hXR,
      (supportedCritical_univ_iff (zoneT S Q univ j hj) hG X).2 hXC⟩
  -- `X = U₀^{v'} = (C(B)^{v⁻¹})^{v'} = (e^{ia₀ℋ(B)})^{v' v⁻¹ u(B)}`
  refine ⟨v' * v⁻¹ * zoneU S Q hj c B, fun x ↦ G.carrier.mul_mem (G.carrier.mul_mem (hv'G x)
    (G.carrier.inv_mem (hvG x))) (hu x), ?_⟩
  have h : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) X =
      restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        ((zoneEc c B).gauge (v' * v⁻¹ * zoneU S Q hj c B)) := by
    rw [restrictSupport_gauge, ← gaugeSupportedConfig_gaugeSupportedConfig, ← restrictSupport_gauge,
      hv, hv']
    exact (congrArg (fun w ↦ gaugeSupportedConfig _ _ w U₀) (inv_mul_cancel_right v' v)).symm.trans
      (gaugeSupportedConfig_gaugeSupportedConfig v (v' * v⁻¹) U₀).symm
  simpa only [supportedConfigValue_univ] using
    congrArg (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)) h

end CoreLean.RetainedSmallField
