module

public import CoreLean.LP5f
public import CoreLean.LP4h
public import CoreLean.LP4k

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4l: `𝐔^Y(B'')` at a real `B''` of the polydisc

`chart_critical_real` at every real `B''` with `‖B''‖_∞ < C_dε₁`, for the configuration
`𝐔^Y(B'') = e^{ia₀𝒜_{B''}}U₀ = U(B'')^{u_{B''}⁻¹}` of the chart.
* `SupportChart.criticalB`, `chart_criticalB_real`. -/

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

/-- `𝐔^Y(B'') = e^{ia₀𝒜_{B''}}U₀`. -/
abbrev SupportChart.criticalB {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (B : LBond T → Mat) : Config N (SequenceAverages.N0 T) :=
  AverageHolo.moveC (supportedConfigValue T Yf d.U₀) (aC T • d.formB B)

/-- `u_{B''}`. -/
abbrev SupportChart.uB {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (B : LBond T → Mat) : Site (SequenceAverages.N0 T) → GLN :=
  principalAdmissibleTransformation T .mean (supportedConfigValue T Yf d.U₀) (d.criticalB B)

theorem chart_moved_eq_gauge {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (B : LBond T → Mat) : d.moved B = (d.criticalB B).gauge (d.uB B) := rfl

/-- **`𝐔^Y(B'')` is critical and regular at a real `B''`.** -/
theorem chart_criticalB_real (hComplex : G.carrier ≤ G.complexified) {U V : SupportedConfig T Yf N}
    (d : SupportChart hG Q P hm Y U V) (B : LBond T → Mat) (hBn : ‖B‖ < P.C_d * d.ε₁) (hBr : ∀ c, B c ∈ G.lie)
    {α : ℝ}
    (hOrb : RetainedSupportedMinimalOrbitAt hG T Yf
      (retainedBackgroundMovedData (supportData hG Q P hm Y U) B) P.aV0 α)
    (hcov : ∀ (V₀ : LBond T → Matˣ) (u : Site (SequenceAverages.N0 T) → Matˣ), (∀ x, u x ∈ G.carrier) →
      ∀ X : SupportedConfig T Yf N, X ∈ SupportedDataFibre T Yf V₀ → SupportedRegularField T hG Yf X α →
        SupportedCriticalField T hG Yf X → SupportedCriticalField T hG Yf (gaugeSupportedConfig T Yf u X)) :
    SupportedCriticalField T hG Yf (restrictSupport T Yf (d.criticalB B)) ∧
      SupportedRegularField T hG Yf (restrictSupport T Yf (d.criticalB B)) α ∧ (∀ x, d.uB B x ∈ G.carrier) ∧
      (∀ μ x, d.formB B μ x ∈ G.lie) := by
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hAll B hBn (fun c => GaugeGroup.lie_subset_lieC (hBr c))
  obtain ⟨hAl, hwG, -, hmin⟩ := hR hBr
  have hO := hOrb
  obtain ⟨X, hXreg, -, hRep, hCrit⟩ := hO
  have hcrit := hCrit _ hmin
  obtain ⟨u, hu, -, hX⟩ := (hRep _).mp ⟨hmin.1, hmin.2.1, hcrit⟩
  have hreg : SupportedRegularField T hG Yf (restrictSupport T Yf (d.moved B)) α := by
    have e : restrictSupport T Yf (d.moved B) = gaugeSupportedConfig T Yf u X := hX
    rw [e]
    exact gauge_supported_regular (S := (T)) hG Yf hComplex u hu X hXreg
  have hwinv : ∀ x, (d.uB B x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hwG x)
  have hcrit_eq : restrictSupport T Yf (d.criticalB B) =
      gaugeSupportedConfig T Yf (fun x => (d.uB B x)⁻¹) (restrictSupport T Yf (d.moved B)) := by
    rw [restrict_gauge_eq]
    congr 1
    funext μ x
    show d.criticalB B μ x = (d.uB B x)⁻¹ * (d.uB B x * d.criticalB B μ x * (d.uB B (x + unit _ μ))⁻¹) *
      ((d.uB B (x + unit _ μ))⁻¹)⁻¹
    group
  refine ⟨?_, ?_, hwG, hAl⟩
  · rw [hcrit_eq]
    exact hcov _ _ hwinv _ hmin.1 hreg hcrit
  · rw [hcrit_eq]
    exact gauge_supported_regular (S := (T)) hG Yf hComplex _ hwinv _ hreg

end RetainedSmallField
end CoreLean

end
