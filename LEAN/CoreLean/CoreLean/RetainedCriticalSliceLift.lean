module

public import CoreLean.RetainedCriticalLocalMinimum
public import CoreLean.RetainedDivergenceFixedFieldNorm

@[expose] public section

/-! The corrected nearby field gives a representative in the
first fixed point's real Landau slice. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "𝑛[" U ", " A "]" => landauFieldNorm U (fun _ => 1) A

/-- A convergent real Landau representative in the same data fibre
lifts to the actual first fixed-point slice. -/
theorem retained_critical_slice_lift_of_corrected_fields {hG : G.LieInput} {U : Config N (SequenceAverages.N0 S)}
    {α₀ a₄ B_H C₆ t : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (b : Rows)
    (hCharts : RetainedCriticalChartsAt S G U t)
    (hH : ∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x,
      retainedLinearisingHpi hG Ω U (current (aC S) hG U) ν i x ∈ G.lie)
    (hKH : retainedFunctionalGauge hG Ω U ∘ₗ retainedLinearisingHpi hG Ω U (current (aC S) hG U) = 0) :
    let r := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let B := retainedCriticalSliceCentre d b
    let A := retainedCriticalSolutionOne d b
    let W := constraintChartMove S U A
    let F := 𝓝[DataFibre S G (layerData S W)] W
    𝑣[B] ≤ r →
    𝑛[U, B - retainedCriticalLiftOne hG U b] < a₄ →
    𝑣[A] < min t (r / 4) →
    retainedLinearisingConstraint Ω U A = b →
    ContinuousAt (retainedConstraintRemainder Ω U) A →
    ∀ Y : Cfg → Forms, Tendsto Y F (𝓝 A) →
      (∀ᶠ V in F, (∀ i x, Y V i x ∈ G.lie) ∧ retainedFunctionalGauge hG Ω U (Y V) = 0 ∧
        layerData S (constraintChartMove S U (Y V)) = layerData S W ∧
        action V = action (constraintChartMove S U (Y V))) →
      RetainedCriticalSliceLiftAt d b := by
  intro r B A W F hBr hInside hAs hAq hC Y hY hYprops
  let H := retainedLinearisingHpi hG Ω U (current (aC S) hG U)
  let C := retainedConstraintRemainder Ω U
  let L := retainedCriticalLiftOne hG U b
  let Z (V : Cfg) := Y V + H (C (Y V))
  have hTA : retainedCriticalTransform d B = A := rfl
  have hBrem : d.D B = C A := ((d.linearising.solves B hBr).2).trans (congrArg C hTA)
  have hAplus : A + H (C A) = B := by
    rw [← hBrem, ← hTA]
    exact sub_add_cancel B _
  have hZ : Tendsto Z F (𝓝 B) := by
    rw [← hAplus]
    exact hY.add (H.toContinuousLinearMap.continuous.continuousAt.tendsto.comp (hC.tendsto.comp hY))
  have hZnear : ∀ᶠ V in F, 𝑛[U, Z V - L] < a₄ := by
    have hL : ContinuousAt (fun _ : Forms => L) B := continuousAt_const
    have hc := (landauFieldNorm_one_continuous U).continuousAt.comp (continuousAt_id.sub hL)
    exact hZ.eventually (hc.eventually_lt continuousAt_const hInside)
  have hYnear : ∀ᶠ V in F, 𝑣[Y V] < min t (r / 4) := by
    have hc : ContinuousAt (fun A : Forms => 𝑣[A]) A := by
      simp only [← retainedLinearisingFineScale_norm]
      exact (retainedLinearisingFineScale S).continuous.norm.continuousAt
    exact hY.eventually (hc.eventually_lt continuousAt_const hAs)
  change ∀ᶠ V in F, ∃ B ∈ retainedCriticalSlice hG U a₄ b, (action V).re = retainedCriticalSliceAction d B
  filter_upwards [hYprops, hYnear, hZnear] with V hV hYv hZv
  obtain ⟨hReal, hLandau, hData, hAct⟩ := hV
  have hYr : 𝑣[Y V] < r / 4 := hYv.trans_le (min_le_right _ _)
  have hYt : 𝑣[Y V] < t := hYv.trans_le (min_le_left _ _)
  have hRel := (hCharts.same_data_iff (Y V) A hYt (hAs.trans_le (min_le_left _ _))).mp hData
  have hConstraint : retainedLinearisingConstraint Ω U (Y V) = b := by
    rw [← hAq]
    funext c
    rw [retained_critical_torus_constraint, retained_critical_torus_constraint, hRel]
  obtain ⟨Y', hY'real, hTY', hY'gauge, hQY', hY'v, _⟩ := retained_critical_real_preimage hG U d
    (Y V) hReal hLandau hYr.le hH (hCharts.remainder_real (Y V) hReal hYt) hKH
  have hY'bound : 𝑣[Y'] ≤ r := by
    have hr : 0 ≤ r := (retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) (Y V)).trans
      (hYr.le.trans (by
        have h := (retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) (Y V)).trans hYr.le
        linarith only [h]))
    linarith only [hY'v, hYr, hr]
  have hY'rem : d.D Y' = C (Y V) := ((d.linearising.solves Y' hY'bound).2).trans (congrArg C hTY')
  have hY'Z : Y' = Z V := by
    change Y' - H (d.D Y') = Y V at hTY'
    rw [hY'rem] at hTY'
    exact eq_add_of_sub_eq hTY'
  have hSlice : Y' ∈ retainedCriticalSlice hG U a₄ b :=
    ⟨hY'real, hQY'.trans hConstraint, hY'gauge,
      by change 𝑛[U, Y' - L] ≤ a₄; rw [hY'Z]; exact hZv.le⟩
  refine ⟨Y', hSlice, ?_⟩
  rw [hAct, constraintChartMove_action]
  change (action (AverageHolo.moveC U (aC S • Y V))).re =
    (action (AverageHolo.moveC U (aC S • retainedCriticalTransform d Y'))).re
  rw [hTY']

end

end CoreLean.WalkLocal