module

public import CoreLean.RetainedMinimalOrbitComparisonStatement
public import CoreLean.RetainedVariationalAveraging

@[expose] public section

/-! The common axial and covariance chart used in the global proof. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  RetainedAxialRepresentative RetainedAdmissiblePair PairConcrete RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)

structure RetainedMinimalOrbitGaugeAt (hG : G.LieInput) (S : SeqDom) (α : ℝ) : Prop where
  axial : ∀ U : Config N (SequenceAverages.N0 S), RegularField S hG U α → AxialTransportData G S .mean U
  critical : ∀ (U : Config N (SequenceAverages.N0 S)), RegularField S hG U α →
    CriticalField S hG U → ∀ u : Site (SequenceAverages.N0 S) → Matˣ,
    (∀ x, u x ∈ G.carrier) → CriticalField S hG (U.gauge u)

/-- The same regularity threshold supplies the axial chart and
preserves criticality under the real gauges of the global proof. -/
theorem retained_minimal_orbit_gauge_chart (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ α : ℝ, 0 ≤ α → (S.L : ℝ)^2 * α ≤ c → RetainedMinimalOrbitGaugeAt hG S α := by
  obtain ⟨c₄, _, cSmall, C₁, C₂, _, _, hs, _, _, _, _, _, hPair⟩ :=
    retained_admissible_pair_small_fields_all_scales G hGc h hh (r₀ := 1) zero_lt_one
  obtain ⟨cCov, hcCov, hCov⟩ := retained_problem_covariance G hG hGc hconn h hh
  refine ⟨min cSmall cCov, lt_min hs hcCov, ?_⟩
  intro T hT hRM α hα hSmall
  constructor
  · intro U hReg
    have hRM' : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
    have hPairU : AdmissiblePairAt G T U 0 0 c₄ C₁ C₂ :=
      (hPair T hT hRM' U 0 0 α hα (hSmall.trans (min_le_left _ _)) hReg.1
        (fun j hj => (hReg.2 j hj).1) (fun i x => by
          have hr : 0 ≤ cSmall / 2 := div_nonneg hs.le (by norm_num)
          simpa only [Pi.zero_apply, norm_zero, mul_zero] using And.intro hr hr)).1
    have hTrans := (hPairU.mean_transports (fun _ _ => G.zero_mem_lie) (fun _ _ => G.zero_mem_lie)).1
    simpa only [smul_zero, moveC_zero] using hTrans
  · intro U hReg hCritical u hu
    have h := hCov T hT hRM α hα (hSmall.trans (min_le_right _ _)) (layerData T U) u hu
    exact h.2.2.1 U ⟨⟨hReg.1, rfl⟩, hReg⟩ hCritical

/-- Axial normalisation fixes the prescribed data and regularity bound. -/
theorem minimal_orbit_axial (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) {U W : Cfg} {V : LBond S → Matˣ} {α : ℝ}
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hChart : RetainedMinimalOrbitGaugeAt hG S α)
    (hU : RegularField S hG U α) (hW : RegularField S hG W α) (hWF : W ∈ DataFibre S G V) :
    ∃ g : Fine → Matˣ, IsAxialRepresentative G S .mean U W g ∧
      (W.gauge g) ∈ DataFibre S G V ∧ RegularField S hG (W.gauge g) α := by
  obtain ⟨g, hAx, _⟩ :=
    retained_axial_representative_unique S .mean U W (hChart.axial U hU) (hChart.axial W hW)
  have hData := DataFibre.gauge hWF hAx.1
  have hFix : gaugeLayerData S V g = V := by
    rw [← hWF.2, ← layerData_gauge, layerData_gauge_fixing_determining S W g hAx.2.1 hRM]
  rw [hFix] at hData
  exact ⟨g, hAx, hData, hW.gauge hComplex g hAx.1⟩

end

end CoreLean.RetainedVariational