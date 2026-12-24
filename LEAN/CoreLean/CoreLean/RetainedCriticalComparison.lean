module

public import CoreLean.RetainedCriticalComparisonStatement
public import CoreLean.RetainedCriticalNearbyChart
public import CoreLean.RetainedFunctional

@[expose] public section

/-! The uniform critical chart gives a real preimage for every small
Landau competitor and the uniqueness of the zero-move representative. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  PairConcrete RelativeAverage BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)

theorem retained_critical_comparison_of_charts (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ a₅ t : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (ht : 0 < t) (ha : a₅ < t)
    (ha₃ : a₅ ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B / 4)
    (hCharts : RetainedCriticalChartsAt S G U t) (hNear : RetainedCriticalNearbyChartAt S G U t)
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U))
    (hHreal : ∀ b : Rows, (∀ c, b c ∈ G.lie) → ∀ i x,
      retainedLinearisingHpi hG Ω U (current (aC S) hG U) b i x ∈ G.lie) :
    RetainedCriticalComparisonAt d a₅ := by
  constructor
  · intro A hA hLandau hSize
    have hv : landauValueNorm (fun _ => 1) (-1) A ≤ a₅ :=
      (le_max_left _ _).trans hSize
    have hKH : retainedFunctionalGauge hG Ω U ∘ₗ
        retainedLinearisingHpi hG Ω U (current (aC S) hG U) = 0 :=
      LinearMap.ext fun b => retainedFunctional_Hpi_gauge hG Ω U _ hCurrent rfl b
    obtain ⟨B, hB, hT, hGauged, hQ, _, hBound⟩ :=
      retained_critical_real_preimage hG U d A hA hLandau (hv.trans ha₃) hHreal
        (hCharts.remainder_real A hA (hv.trans_lt ha)) hKH
    exact ⟨B, hB, hT, hGauged, hQ, hBound⟩
  · intro u hu hAdm hAx
    have h0 : landauValueNorm (S := S) (fun _ => 1) (-1) (0 : Forms) < t := by
      rwa [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
    have h := (hNear.representative (0 : Forms) (fun _ _ => G.zero_mem_lie) h0).2.2 u hu hAdm
    rw [smul_zero, moveC_zero] at h
    rw [constraintChartMove_zero] at h
    exact (h hAx).symm

end

end CoreLean.WalkLocal