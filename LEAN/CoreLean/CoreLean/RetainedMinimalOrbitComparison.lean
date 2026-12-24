module

public import CoreLean.RetainedMinimalOrbitGauge
public import CoreLean.RetainedCriticalRegularSolution
public import CoreLean.RetainedNearbyCritical

@[expose] public section

/-! Comparison in the exact affine slice of the final truncation. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  RetainedAxialRepresentative PairConcrete RelativeAverage BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)

/-- The real preimage of the Landau competitor lies in the precise
radius of the slice and has the action of the untransformed competitor. -/
theorem retained_minimal_orbit_competitor_slice (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (V : LBond S → Matˣ) (v : Fine → Matˣ) (hv : ∀ x, v x ∈ G.carrier)
    {aV0 a₅ ε B₂ : ℝ} (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0) (hRegU : RegularField S hG U aV0)
    (hCompare : RetainedCriticalComparisonAt d a₅)
    (hLift : B_H * nearbyCriticalLayerNorm S (constraintField S .mean (gaugeLayerData S V v) (layerData S U)) ≤ a₄ / 4)
    (hSmall : B₂ * ε ≤ a₅) (hSliceRadius : B₂ * ε ≤ a₄ / 4)
    (hLandau : ∀ W ∈ DataFibre S G (gaugeLayerData S V v), RegularField S hG W aV0 →
      InAxialGauge S .mean U W → RetainedLandauGaugeAt S hG Ω U W ε B₂)
    (hReal : ∀ c, constraintField S .mean (gaugeLayerData S V v) (layerData S U) c ∈ G.lie)
    (W : Cfg) (hW : W ∈ DataFibre S G V) (hRW : RegularField S hG W aV0) :
    let b : Rows := fun c => constraintField S .mean (gaugeLayerData S V v) (layerData S U) c.val
    ∃ B ∈ retainedCriticalSlice hG U a₄ b, (action W).re = retainedCriticalSliceAction d B := by
  intro b
  let V' := gaugeLayerData S V v
  let Wv := W.gauge v
  have hWv : Wv ∈ DataFibre S G V' := DataFibre.gauge hW hv
  obtain ⟨g, hg, hWX, hWReg⟩ := minimal_orbit_axial hG hComplex hRM hGauge hRegU
    (hRW.gauge hComplex v hv) hWv
  let W' := Wv.gauge g
  obtain ⟨u, A, _, _, hA, hMove, hLandauA, hBounds, hRel⟩ := hLandau W' hWX hWReg hg.2.2
  have hNorm := critical_regular_field_norm_of_regional S U A hBounds
  obtain ⟨B, hB, hTB, hLandauB, hQB, hBn⟩ := hCompare.preimage A hA hLandauA (hNorm.trans hSmall)
  have hQ : retainedLinearisingConstraint Ω U A = b := by
    funext c
    rw [retained_critical_torus_constraint, hRel, hWX.2]
  have hL : landauFieldNorm U (fun _ => 1) (retainedCriticalLiftOne hG U b) ≤ a₄ / 4 := by
    refine (d.lift_bound b (fun c => G.lie_subset_lieC (hReal c.val))).2.trans ?_
    change B_H * retainedLinearisingLayerNorm Ω (fun _ => 1)
      (fun c => constraintField S .mean V' (layerData S U) c.val) ≤ a₄ / 4
    rw [retained_critical_torus_layer_norm]
    exact hLift
  have hRadius : landauFieldNorm U (fun _ => 1) (B - retainedCriticalLiftOne hG U b) ≤ a₄ := by
    refine (landauFieldNorm_sub_le U _ (fun _ => zero_le_one) _ _).trans ?_
    have hW := hNorm.trans hSliceRadius
    have h₀ := landauFieldNorm_nonneg U (fun _ => 1) (fun _ => zero_le_one) A
    linarith only [hBn, hW, hL, h₀]
  refine ⟨B, ⟨hB, hQB.trans hQ, hLandauB, hRadius⟩, ?_⟩
  calc
    (action W).re = (action Wv).re := congrArg Complex.re (action_gauge W v).symm
    _ = (action W').re := congrArg Complex.re (action_gauge Wv g).symm
    _ = (action (W'.gauge (fun x => (u x)⁻¹))).re :=
      congrArg Complex.re (action_gauge W' (fun x => (u x)⁻¹)).symm
    _ = (action (AverageHolo.moveC U (aC S • A))).re := congrArg (fun F => (action F).re) hMove
    _ = retainedCriticalSliceAction d B := by
      change (action (AverageHolo.moveC U (aC S • A))).re =
        (action (AverageHolo.moveC U (aC S • retainedCriticalTransform d B))).re
      rw [hTB]

/-- The physical solution of the final truncation minimises the action
among all competitors of the stated regularity in the original fibre. -/
theorem retained_minimal_orbit_global_comparison (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (V : LBond S → Matˣ) (v : Fine → Matˣ) (hv : ∀ x, v x ∈ G.carrier)
    {aV0 a₅ ε B₂ s B₅ CJ : ℝ} (hRM : S.L ≤ S.R * S.L ^ S.mM) (ha₄ : 0 ≤ a₄)
    (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0) (hRegU : RegularField S hG U aV0)
    (hCompare : RetainedCriticalComparisonAt d a₅) (hMinimum : RetainedCriticalSliceMinimumAt d)
    (hNearby : RetainedNearbyCriticalConclusion hG S U (gaugeLayerData S V v) s B₅ CJ
      (fun b => retainedCriticalSolution d (fun c => b c.val))
      (fun b => retainedCriticalSolutionOne d (fun c => b c.val)))
    (hLift : B_H * nearbyCriticalLayerNorm S (constraintField S .mean (gaugeLayerData S V v) (layerData S U)) ≤ a₄ / 4)
    (hSmall : B₂ * ε ≤ a₅) (hSliceRadius : B₂ * ε ≤ a₄ / 4)
    (hLandau : ∀ W ∈ DataFibre S G (gaugeLayerData S V v), RegularField S hG W aV0 →
      InAxialGauge S .mean U W → RetainedLandauGaugeAt S hG Ω U W ε B₂)
    (hReal : ∀ c, constraintField S .mean (gaugeLayerData S V v) (layerData S U) c ∈ G.lie) :
    RetainedMinimalOrbitComparisonAt d V v aV0 := by
  let b₀ := constraintField S .mean (gaugeLayerData S V v) (layerData S U)
  let b : Rows := fun c => b₀ c.val
  let A := retainedCriticalSolution d b
  let U' := retainedMinimalOrbitCandidate d V v
  obtain ⟨hEq, _, _, _, _, _, hData, _⟩ := hNearby
  have hUData : U' ∈ DataFibre S G V := by
    change constraintChartMove S U A ∈ DataFibre S G (gaugeLayerData S V v) at hData
    have h := DataFibre.gauge hData (fun x => G.carrier.inv_mem (hv x))
    rw [gaugeLayerData_inv] at h
    exact h
  have hCentre :
      (action U').re = retainedCriticalSliceAction d (retainedCriticalSliceCentre d b) := by
    change (action ((constraintChartMove S U A).gauge (fun x => (v x)⁻¹))).re = _
    rw [action_gauge, constraintChartMove_action]
    change (action (AverageHolo.moveC U (aC S • A))).re =
      (action (AverageHolo.moveC U (aC S • retainedCriticalSolutionOne d b))).re
    change A = retainedCriticalSolutionOne d b at hEq
    rw [hEq]
  have hLift' : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄ := by
    change B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) (fun c => b₀ c.val) ≤ a₄
    rw [retained_critical_torus_layer_norm b₀]
    exact hLift.trans (by linarith)
  obtain ⟨_, hStrict⟩ := hMinimum b (fun c => hReal c.val) hLift'
  intro hReg
  refine ⟨hUData, hReg, ?_⟩
  intro Y hY hRY
  obtain ⟨B, hB, hAB⟩ := retained_minimal_orbit_competitor_slice hG hComplex d V v hv hRM
    hGauge hRegU hCompare hLift hSmall hSliceRadius hLandau hReal Y hY hRY
  rw [hCentre, hAB]
  by_cases h : B = retainedCriticalSliceCentre d b
  · rw [h]
  · exact (hStrict B hB h).le

end

end CoreLean.RetainedVariational