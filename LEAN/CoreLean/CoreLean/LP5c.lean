module

public import CoreLean.P3B2
public import CoreLean.LP3e
public import CoreLean.LP5b

@[expose] public section

/-! # `lem:layer-pair`(v), LP5c: the two continuations agree at real points

The step "two continuations" of the proof of `lem:derived-real-part`, at a real point. Let `d` and `d'` be charts at
the gauge fields `U` and `U'` and one configuration `𝐔`, `B''` and `β` real with `e^{iβ}V₀ = e^{iB''}V₀'` on the layer
bonds of the support. Both `U'(B'')` and `U(β)` are minimal configurations for these data (the real clause of
`lem:support-moved-minimiser`), and both are in the axial gauge, `U₀` and `U₀'` being so. By the uniqueness of the
supported axial minimiser (`RetainedSupportedMinimalOrbitAt.axial_minimum_unique`, which is `thm:minimiser`(ii) on the
support with `lem:axial-representative`) they agree on the bonds of the support.
* `inAxialGauge_oneC_of_axial`, `derived_real_point`. -/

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

/-- A configuration in the axial gauge of a configuration which is in the axial gauge is in the axial gauge. -/
theorem inAxialGauge_oneC_of_axial (T : SeqDom) {U₀ W : Config N (SequenceAverages.N0 T)}
    (hW : InAxialGauge T .mean U₀ W) (hU₀ : IsAxialGauge T U₀) :
    InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) W := by
  intro p j hj z hz x
  rw [hW p j hj z hz x, hU₀ p j hj z hz x, RetainedGauge.averaged_oneC]
  exact (RelativeAverage.trans_oneC _ _ _).symm

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **The two continuations agree at a real point** (see the module documentation). -/
theorem derived_real_point {U U' V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (d' : SupportChart hG Q P hm Y U' V) (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    (hComplex : G.carrier ≤ G.complexified) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig T Yf N) (α : ℝ), 0 ≤ α → (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField T hG Yf X α → AxialTransportData G T .mean (supportedConfigValue T Yf X))
    (B'' β : LBond T → Mat) (hB''r : ∀ c, B'' c ∈ G.lie) (hB''n : ‖B''‖ < P.C_d * d'.ε₁)
    (hβr : ∀ c, β c ∈ G.lie) (hβn : ‖β‖ < P.C_d * d.ε₁)
    (hdata : ∀ c ∈ retainedLayerBonds T ((T).ef '' Yf),
      retainedBackgroundMovedData (supportData hG Q P hm Y U) β c =
        retainedBackgroundMovedData (supportData hG Q P hm Y U') B'' c)
    {α : ℝ} (hα : 0 ≤ α) (hαc : (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax)
    (hOrbit : RetainedSupportedMinimalOrbitAt hG T Yf
      (retainedBackgroundMovedData (supportData hG Q P hm Y U') B'') P.aV0 α) :
    restrictSupport T Yf (d'.moved B'') = restrictSupport T Yf (d.moved β) := by
  obtain ⟨-, -, hAll'⟩ := d'.move
  obtain ⟨-, -, -, -, -, -, hAx', -, hR', -⟩ :=
    hAll' B'' hB''n (fun c => GaugeGroup.lie_subset_lieC (hB''r c))
  obtain ⟨-, -, -, h₁⟩ := hR' hB''r
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, -, hAx, -, hR, -⟩ := hAll β hβn (fun c => GaugeGroup.lie_subset_lieC (hβr c))
  obtain ⟨-, -, -, h₂⟩ := hR hβr
  have h₂' := (supportedMinimal_congr hdata _).1 h₂
  -- both are in the axial gauge
  have hAx₁ : InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) (d'.moved B'') :=
    inAxialGauge_oneC_of_axial T hAx' d'.axial
  have hAx₂ : InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) (d.moved β) :=
    inAxialGauge_oneC_of_axial T hAx d.axial
  -- the transport data of the first
  have hChart₁ : AxialTransportData G T .mean
      (supportedConfigValue T Yf (restrictSupport T Yf (d'.moved B''))) := by
    have hO := hOrbit
    obtain ⟨X, hXreg, -, hRep, hCrit⟩ := hO
    obtain ⟨u, hu, -, hX₁⟩ := (hRep _).mp ⟨h₁.1, h₁.2.1, hCrit _ h₁⟩
    refine hAxC _ α hα hαc ?_
    have hX₁' : restrictSupport T Yf (d'.moved B'') = gaugeSupportedConfig T Yf u X := hX₁
    rw [hX₁']
    exact RetainedVariational.gauge_supported_regular (S := (T)) hG Yf hComplex u hu X hXreg
  exact RetainedSupportedMinimalOrbitAt.axial_minimum_unique Yf hcol hRM hOrbit RelativeAverage.oneC _ _
    (WalkFamilies.axialTransportData_oneC G T) hChart₁ h₁ h₂' hAx₁ hAx₂

end RetainedSmallField
end CoreLean

end
