module

public import CoreLean.LP5c
public import CoreLean.LIIh
public import CoreLean.LIIj

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIk: the configuration of the transformed chart at a real point

Let `d` be a chart at `(U, 𝐔)` and `dk` a chart at a pair whose data are the transforms by `k` of those of `U`
(`k` with values in `G`). At a real `z` in both polydiscs, with orbits of small constant for the moved data of both,
`U_k(β(z)) = U(z)^{k̄}` on the support, `β = devGauge k`: both are supported minimal fields of the data moved by `β(z)`
(the chart's real clause; for `U(z)^{k̄}` by `minimal_gauge_any`, `gaugeLayerData_blockConst`, `movedData_gauge`), both
are in the axial gauge relative to `id` (`inAxialGauge_oneC_of_axial`; `axial_oneC_blockConst`), so they agree
(`axial_minimum_unique`).
* `chart_gauge_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- The regularity of a minimal field of data with an orbit (as in `chart_moved_real_of_min`). -/
theorem regular_of_orbit_min (hComplex : G.carrier ≤ G.complexified) {V₀ : LBond T → Matˣ} {α : ℝ}
    (hOrb : RetainedSupportedMinimalOrbitAt hG T Yf V₀ P.aV0 α) (X : SupportedConfig T Yf N)
    (hmin : SupportedMinimalField T hG Yf P.aV0 V₀ X) : SupportedRegularField T hG Yf X α := by
  have hO := hOrb
  obtain ⟨X₀, hXreg, -, hRep, hCrit⟩ := hO
  have hcrit := hCrit _ hmin
  obtain ⟨u, hu, -, hX⟩ := (hRep _).mp ⟨hmin.1, hmin.2.1, hcrit⟩
  have e : X = gaugeSupportedConfig T Yf u X₀ := hX
  rw [e]
  exact gauge_supported_regular (S := (T)) hG Yf hComplex u hu X₀ hXreg

/-- **`U_k(β(z)) = U(z)^{k̄}` on the support at a real `z`.** -/
theorem chart_gauge_real (hComplex : G.carrier ≤ G.complexified) {U V U' V' : SupportedConfig T Yf N}
    (d : SupportChart hG Q P hm Y U V) (dk : SupportChart hG Q P hm Y U' V')
    (k : Site (SequenceAverages.N0 T) → GLN) (hk : ∀ x, k x ∈ G.carrier)
    (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig T Yf N) (α : ℝ), 0 ≤ α → (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField T hG Yf X α → AxialTransportData G T .mean (supportedConfigValue T Yf X))
    (hdata : ∀ c ∈ retainedLayerBonds T ((T).ef '' Yf),
      supportData hG Q P hm Y U' c = gaugeLayerData T (supportData hG Q P hm Y U) k c)
    (z : LBond T → Mat) (hz : ‖z‖ < P.C_d * d.ε₁) (hzk : ‖devGauge T k z‖ < P.C_d * dk.ε₁)
    (hzr : ∀ c, z c ∈ G.lie) {α α' : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α')
    (hαc : (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax) (hα'c : (((T).L : ℕ) : ℝ) ^ 2 * α' ≤ cax)
    (hOrb : RetainedSupportedMinimalOrbitAt hG T Yf
      (retainedBackgroundMovedData (supportData hG Q P hm Y U) z) P.aV0 α)
    (hOrbk : RetainedSupportedMinimalOrbitAt hG T Yf
      (retainedBackgroundMovedData (supportData hG Q P hm Y U') (devGauge T k z)) P.aV0 α') :
    restrictSupport T Yf (dk.moved (devGauge T k z)) =
      gaugeSupportedConfig T Yf (blockConst T k) (restrictSupport T Yf (d.moved z)) := by
  classical
  have hβr : ∀ c, devGauge T k z c ∈ G.lie := fun c => GaugeGroup.Ad_mem_lie (hk _) (hzr c)
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, -, hAx, -, hR, -⟩ := hAll z hz (fun c => GaugeGroup.lie_subset_lieC (hzr c))
  obtain ⟨-, -, -, hmin⟩ := hR hzr
  obtain ⟨-, -, hAllk⟩ := dk.move
  obtain ⟨-, -, -, -, -, -, hAxk, -, hRk, -⟩ := hAllk _ hzk (fun c => GaugeGroup.lie_subset_lieC (hβr c))
  obtain ⟨-, -, -, hmink⟩ := hRk hβr
  -- the axial gauge relative to `id`
  have hAx1 : InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T))
      (dk.moved (devGauge T k z)) := inAxialGauge_oneC_of_axial T hAxk dk.axial
  set C := d.moved z with hCdef
  set C' := supportedConfigValue T Yf (restrictSupport T Yf C) with hC'def
  have hAxC0 : InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) C :=
    inAxialGauge_oneC_of_axial T hAx d.axial
  have hAxC' : InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) C' :=
    retained_support_axial_congr Yf hcol hRM RelativeAverage.oneC RelativeAverage.oneC C C' rfl
      (by rw [hC'def, support_config_restrict]) hAxC0
  have hreg := regular_of_orbit_min hComplex hOrb _ hmin
  have hF : AxialTransportData G T .mean C' := hAxC _ α hα hαc hreg
  have hAx2 : InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T))
      (C'.gauge (blockConst T k)) := axial_oneC_blockConst T C' hF hAxC' k hk
  -- the minimality of `U(z)^{k̄}` for the transformed moved data
  have hmin2 : SupportedMinimalField T hG Yf P.aV0
      (retainedBackgroundMovedData (supportData hG Q P hm Y U') (devGauge T k z))
      (restrictSupport T Yf (C'.gauge (blockConst T k))) := by
    have h := minimal_gauge_any hComplex T Yf hcol hRM (blockConst T k) (blockConst_mem T k hk) _ _ hmin
    rw [gaugeLayerData_blockConst, ← movedData_gauge] at h
    refine (supportedMinimal_congr (fun c hc => ?_) _).1 h
    simp only [retainedBackgroundMovedData, hdata c hc]
  have hregk := regular_of_orbit_min hComplex hOrbk _ hmink
  have hChart₁ : AxialTransportData G T .mean
      (supportedConfigValue T Yf (restrictSupport T Yf (dk.moved (devGauge T k z)))) := hAxC _ α' hα' hα'c hregk
  exact hOrbk.axial_minimum_unique Yf hcol hRM RelativeAverage.oneC _ _ (WalkFamilies.axialTransportData_oneC G _)
    hChart₁ hmink hmin2 hAx1 hAx2

end RetainedSmallField
end CoreLean

end
