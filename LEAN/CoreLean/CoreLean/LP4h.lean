module

public import CoreLean.LayerPairMainStatement
public import CoreLean.LP5b

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4h: `𝐔^Y` is critical at a real point

At a real deviation `B` the chart's configuration `C(B) = U(B)` is minimal for the moved data (the real clause of
`lem:support-moved-minimiser`), hence critical and, by the orbit of these data, regular with the orbit's constant; and
`𝐔^Y = C(B)^{w_B⁻¹}` with `w_B` in `G`. The gauge covariance of the supported problem (`lem:problem-covariance`,
`retained_support_problem_covariance`) carries criticality and regularity to `𝐔^Y`.
* `restrict_gauge_eq`, `chart_critical_real`. -/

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

/-- The gauge transform of a restriction is the restriction of the gauge transform. -/
theorem restrict_gauge_eq (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (C : Config N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → GLN) :
    gaugeSupportedConfig T W u (restrictSupport T W C) = restrictSupport T W (C.gauge u) := by
  funext b
  simp only [gaugeSupportedConfig, restrictSupport, Config.gauge]
  rw [support_config_value_on T W C _ _ b.property]

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **`𝐔^Y` is critical and regular at a real point** (see the module documentation). -/
theorem chart_critical_real (hComplex : G.carrier ≤ G.complexified) {U V : SupportedConfig T Yf N}
    (d : SupportChart hG Q P hm Y U V) (hBr : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lie) {α : ℝ}
    (hOrb : RetainedSupportedMinimalOrbitAt hG T Yf
      (retainedBackgroundMovedData (supportData hG Q P hm Y U) (supportDeviation hG Q P hm Y U V)) P.aV0 α)
    (hcov : ∀ (V₀ : LBond T → Matˣ) (u : Site (SequenceAverages.N0 T) → Matˣ), (∀ x, u x ∈ G.carrier) →
      ∀ X : SupportedConfig T Yf N, X ∈ SupportedDataFibre T Yf V₀ → SupportedRegularField T hG Yf X α →
        SupportedCriticalField T hG Yf X → SupportedCriticalField T hG Yf (gaugeSupportedConfig T Yf u X)) :
    SupportedCriticalField T hG Yf (restrictSupport T Yf d.critical) ∧
      SupportedRegularField T hG Yf (restrictSupport T Yf d.critical) α ∧ (∀ x, d.wB x ∈ G.carrier) := by
  set B := supportDeviation hG Q P hm Y U V with hBdef
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hAll B d.small (fun c => GaugeGroup.lie_subset_lieC (hBr c))
  obtain ⟨-, hwG, -, hmin⟩ := hR hBr
  have hO := hOrb
  obtain ⟨X, hXreg, -, hRep, hCrit⟩ := hO
  have hcrit := hCrit _ hmin
  obtain ⟨u, hu, -, hX⟩ := (hRep _).mp ⟨hmin.1, hmin.2.1, hcrit⟩
  have hreg : SupportedRegularField T hG Yf (restrictSupport T Yf (d.moved B)) α := by
    have e : restrictSupport T Yf (d.moved B) = gaugeSupportedConfig T Yf u X := hX
    rw [e]
    exact gauge_supported_regular (S := (T)) hG Yf hComplex u hu X hXreg
  -- `𝐔^Y = C(B)^{w_B⁻¹}`
  have hwinv : ∀ x, (d.wB x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hwG x)
  have hcrit_eq : restrictSupport T Yf d.critical =
      gaugeSupportedConfig T Yf (fun x => (d.wB x)⁻¹) (restrictSupport T Yf (d.moved B)) := by
    rw [restrict_gauge_eq]
    congr 1
    funext μ x
    show d.critical μ x = (d.wB x)⁻¹ * (d.wB x * d.critical μ x * (d.wB (x + unit _ μ))⁻¹) *
      ((d.wB (x + unit _ μ))⁻¹)⁻¹
    group
  refine ⟨?_, ?_, hwG⟩
  · rw [hcrit_eq]
    exact hcov _ _ hwinv _ hmin.1 hreg hcrit
  · rw [hcrit_eq]
    exact gauge_supported_regular (S := (T)) hG Yf hComplex _ hwinv _ hreg

end RetainedSmallField
end CoreLean

end
