module

public import CoreLean.LP4r

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4s: the configuration of a chart at a real point, for a minimal configuration

For a configuration `𝐕` which is minimal for its own data and has an orbit with a small constant, every chart at a
real deviation gives `U(B) = 𝐕^{W(𝐕)}` on the support (`chart_moved_real`, the regularity of `𝐕` from the orbit, and
`AxialTransportData` from the hypothesis `hAxC`, which `retained_support_axial_chart` provides).
* `chart_moved_real_of_min`. -/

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

section Chart

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **The configuration of a chart at a real point, for a minimal configuration with an orbit.** -/
theorem chart_moved_real_of_min (hComplex : G.carrier ≤ G.complexified) {U V : SupportedConfig T Yf N}
    (d : SupportChart hG Q P hm Y U V) (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig T Yf N) (α : ℝ), 0 ≤ α → (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField T hG Yf X α → AxialTransportData G T .mean (supportedConfigValue T Yf X))
    (hBr : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lie) {α : ℝ} (hα : 0 ≤ α)
    (hαc : (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax)
    (hOrb : RetainedSupportedMinimalOrbitAt hG T Yf (layerData T (supportedConfigValue T Yf V)) P.aV0 α)
    (hVmin : SupportedMinimalField T hG Yf P.aV0 (layerData T (supportedConfigValue T Yf V)) V) :
    restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V)) =
      gaugeSupportedConfig T Yf (blockChainTransport T (supportedConfigValue T Yf V)) V := by
  have hO := hOrb
  obtain ⟨X, hXreg, -, hRep, hCrit⟩ := hO
  have hcrit := hCrit _ hVmin
  obtain ⟨u, hu, -, hX⟩ := (hRep _).mp ⟨hVmin.1, hVmin.2.1, hcrit⟩
  have hreg : SupportedRegularField T hG Yf V α := by
    have e : V = gaugeSupportedConfig T Yf u X := hX
    rw [e]
    exact gauge_supported_regular (S := (T)) hG Yf hComplex u hu X hXreg
  exact chart_moved_real d hcol hRM hBr hOrb hVmin (hAxC V α hα hαc hreg)

end Chart

end RetainedSmallField
end CoreLean

end
