module

public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.Core.LayerDeviation
public import CoreLean.WilsonLoop.Core.MinimiserLocality

@[expose] public section

/-!
# The data of a step on a support

Core (`BALABAN_CORE.tex`), `def:step-setting`(iii) with the setting on a support `W`: the data `V` regular on `W`, and the minimal configuration for `V`
on `W` in the axial gauge, continued by the trivial field, are the data `StepData` of Section 11 with the support `W`.

* `DomainSeq.Support.toStepData`: this structure, from `thm:minimiser` on the support (`MinimalOrbit`).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedGaugedBound RetainedUnit RetainedVariational

namespace DomainSeq.Support

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} [NeZero R] {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}

variable (hr : G.IsLogRadius r) (hG : G.LieInput) (W : D.Support eM₁ heM₁ R₂) (a₀v a₁v : ℝ) (V : Data G S)

/-- **The minimal configuration of a step on a support, continued by the trivial field** (Core, `def:step-setting`(iii)). -/
def stepConfig : Config N (SequenceAverages.N0 D.toSeqDom) :=
  ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V).extend 1).toConfig.cast D.size_eq_N0

/-- The restriction of the configuration to the support is the minimal configuration. -/
theorem restrictSupport_stepConfig :
    restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W.sites : Set (Site S.size))) (W.stepConfig hr hG a₀v a₁v V) =
      (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V).toSupported D.toSeqDom D.size_eq_N0 := by
  rw [stepConfig, ← SupportField.toSupported_restrict, SupportField.restrict_extend]

variable {W a₀v a₁v V} {B₃ ε₁ : ℝ}

/-- The minimal configuration for regular data on a support: its bounds, its minimality, and its gauge. -/
theorem axialMinimiser_facts (hR₂ : 2 ≤ R₂) (hRM : 2 * S.L ≤ R * S.L ^ e) (hO : MinimalOrbit hr D W.sites hG a₀v a₁v B₃)
    (hV : IsRegularData hr D W.sites V ε₁) (hε : 0 ≤ ε₁) (hεa : ε₁ ≤ a₁v) :
    IsMinimal hr D W.sites hG a₀v V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V) ∧
      D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V) ∧
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V ∈ regularFields D W.sites hG (B₃ * ε₁) :=
  have hWL := W.containsLayerBlocks hRM (hR₂.trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _)))
  have hWO := W.containsΩOneBonds (by omega : 0 < R₂)
  ⟨isMinimal_axialMinimiser hRM hWL hWO hO (hε.trans hεa) (hV.mono hεa), isAxialGaugeOn_axialMinimiser hRM hWL hWO hO (hε.trans hεa) (hV.mono hεa),
    axialMinimiser_mem_regularFields hRM hWL hWO hO hε hεa hV⟩

/-- **The data of a step on a support** (Core, `def:step-setting`(iii)): for data `V` which are regular on the support `W` with the constant `ε₁`,
`4B₃ε₁ ≤ a^v_1`, `B₃ε₁ ≤ c₂`, and `0 ≤ a^v_0 ≤ c₂`, the minimal configuration for `V` on `W` in the axial gauge of the mean transports, continued by the
trivial field. -/
@[simps -fullyApplied V ε₁ U]
def toStepData (heM₁1 : 1 ≤ eM₁) (hR₂ : 2 ≤ R₂) (hRM : 2 * S.L ≤ R * S.L ^ e) (hO : MinimalOrbit hr D W.sites hG a₀v a₁v B₃)
    (hV : IsRegularData hr D W.sites V ε₁) (hε : 0 ≤ ε₁) (hεa : ε₁ ≤ a₁v) (h4 : 4 * B₃ * ε₁ ≤ a₁v) (hB₃ : 1 ≤ B₃)
    (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (ha₀ : 0 ≤ a₀v) (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {εBF : ℝ} (hεBF : ε₁ ≤ εBF) :
    StepData hG D.toSeqDom a₀v a₁v B₃ εBF (Site.cast D.size_eq_N0 '' (W.sites : Set (Site S.size))) where
  V := V.toLayer D
  ε₁ := ε₁
  ε₁_nonneg := hε
  ε₁_BF := hεBF
  ε₁_small := h4
  V_G _ := (V _ _ _).2
  regular_on := (isRegularData_iff hr W heM₁1 hRM ((le_mul_of_one_le_left hε hB₃).trans (hc.trans (regAvgSmallConst_le_avgDomainConst G)))).1 hV
  U := W.stepConfig hr hG a₀v a₁v V
  U_G := (LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)
  U_outside μ x hx := by
    rw [stepConfig, ← SupportField.supportedConfigValue_toSupported]
    exact dite_eq_right hx
  U_regular_on := by
    rw [restrictSupport_stepConfig]
    exact (supportedRegularField_toSupported_iff hG _ _ (mul_nonneg (zero_le_one.trans hB₃) hε)).2 (axialMinimiser_facts hr hG hR₂ hRM hO hV hε hεa).2.2
  minimal_on := by
    rw [restrictSupport_stepConfig]
    exact (supportedMinimalField_toSupported_iff hr hRM (W.supportCollar (hR₂.trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _)))) hG ha₀ hc₀).2
      (axialMinimiser_facts hr hG hR₂ hRM hO hV hε hεa).1
  critical_on := by
    rw [restrictSupport_stepConfig]
    exact (hO.isCritical_of_isMinimal hε hεa hV (axialMinimiser_facts hr hG hR₂ hRM hO hV hε hεa).1).supportedCriticalField
  axial := by
    obtain ⟨-, hax, hreg⟩ := axialMinimiser_facts hr hG hR₂ hRM hO hV hε hεa
    have hB0 : 0 ≤ B₃ * ε₁ := mul_nonneg (zero_le_one.trans hB₃) hε
    have h1 := (isAxialGaugeOn_congr_of_Ω_one_subset W.Ω_one_subset V 1 _).1 hax
    rw [IsAxialGaugeOn, Data.background_one] at h1
    exact axialOnBlock_of_isAxialGauge_mean_of_meanChains h1 (meanChains_of_hasSmallPlaquettes hB0 hc fun _ h1 hi ↦
      HasSmallPlaquettes.of_mem_regularFields hG hB0 hreg 1 hi ((D.Ω_anti h1).trans W.Ω_one_subset))

end DomainSeq.Support

end WilsonLoop

end CoreLean

end
