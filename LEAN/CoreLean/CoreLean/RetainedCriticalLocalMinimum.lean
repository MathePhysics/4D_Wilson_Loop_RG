module

public import CoreLean.RetainedCriticalStationarity
public import CoreLean.RetainedVariationalCritical
public import CoreLean.RetainedSupportGeometry
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! From the first fixed point's minimum to criticality on its entire
physical data fibre. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)

/-- The local gauge correction supplies actual representatives in the
slice for fields near the first solution in its own data fibre. -/
def RetainedCriticalSliceLiftAt {hG : G.LieInput} {U : Config N (SequenceAverages.N0 S)}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (b : Rows) : Prop :=
  let A := retainedCriticalSolutionOne d b
  let W := constraintChartMove S U A
  ∀ᶠ V in 𝓝[DataFibre S G (layerData S W)] W,
    ∃ B ∈ retainedCriticalSlice hG U a₄ b, (action V).re = retainedCriticalSliceAction d B

/-- Every nearby real data-fibre competitor has the action of a field
in the strict minimum slice. -/
theorem retained_critical_slice_local_minimum {hG : G.LieInput} {U : Config N (SequenceAverages.N0 S)}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (b : Rows)
    (hb : ∀ c, b c ∈ G.lie) (hSmall : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄)
    (hMinimum : RetainedCriticalSliceMinimumAt d) (hLift : RetainedCriticalSliceLiftAt d b) :
    let A := retainedCriticalSolutionOne d b
    let W := constraintChartMove S U A
    IsLocalMinOn (fun V : Cfg => (action V).re) (DataFibre S G (layerData S W)) W := by
  intro A W
  have hCentre : (action W).re = retainedCriticalSliceAction d (retainedCriticalSliceCentre d b) := by
    rw [show W = constraintChartMove S U A by rfl, constraintChartMove_action]
    rfl
  obtain ⟨_, hStrict⟩ := hMinimum b hb hSmall
  unfold IsLocalMinOn IsMinFilter
  filter_upwards [hLift] with V hV
  obtain ⟨B, hB, hEq⟩ := hV
  rw [hCentre, hEq]
  by_cases h : B = retainedCriticalSliceCentre d b
  · rw [h]
  · exact (hStrict B hB h).le

/-- A local real minimum on the actual fibre is stationary. The
imaginary part of the action vanishes on real gauge fields. -/
theorem retained_critical_stationary_of_local_minimum (U : Cfg)
    (hMin : IsLocalMinOn (fun V : Cfg => (action V).re) (DataFibre S G (layerData S U)) U)
    (hDerivative : ∀ (Γ : ℝ → Cfg), Γ 0 = U →
      (∀ i x, DifferentiableAt ℝ (fun t => (Γ t i x : Mat)) 0) →
      (∀ᶠ t : ℝ in 𝓝 0, Γ t ∈ DataFibre S G (layerData S U)) →
      ∃ c, HasDerivAt (fun t : ℝ => action (Γ t)) c 0) :
    StationaryInDataFibre S G U := by
  intro Γ hΓ₀ hΓ hFibre
  have hDiff (i : Fin 4) (x : Fine) : DifferentiableAt ℝ (fun t => (Γ t i x : Mat)) 0 :=
    (hΓ i x).differentiableAt (by decide)
  obtain ⟨c, hc⟩ := hDerivative Γ hΓ₀ hDiff hFibre
  have hCont : ContinuousAt Γ 0 :=
    continuousAt_config_of_entries S Γ (fun i x => (hΓ i x).continuousAt)
  have hTendsto : Tendsto Γ (𝓝 (0 : ℝ)) (𝓝[DataFibre S G (layerData S U)] U) := by
    rw [nhdsWithin, tendsto_inf, tendsto_principal]
    exact ⟨hΓ₀ ▸ hCont.tendsto, hFibre⟩
  have hMin' : IsLocalMin (fun t : ℝ => (action (Γ t)).re) 0 := by
    unfold IsLocalMinOn IsMinFilter at hMin
    unfold IsLocalMin IsMinFilter
    change ∀ᶠ t in 𝓝 (0 : ℝ), (action (Γ 0)).re ≤ (action (Γ t)).re
    rw [hΓ₀]
    exact hTendsto.eventually hMin
  have hdRe : HasDerivAt (fun t : ℝ => (action (Γ t)).re) c.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  have hdIm : HasDerivAt (fun t : ℝ => (action (Γ t)).im) c.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  have hRe : c.re = 0 := hMin'.hasDerivAt_eq_zero hdRe
  have hIm : c.im = 0 := by
    have hReal : (fun t : ℝ => (action (Γ t)).im) =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [hFibre] with t ht
      rw [(action_gaugeField (NeZero.pos N) ht.1.gauge).1]
      exact Complex.ofReal_im _
    exact (hdIm.congr_of_eventuallyEq hReal.symm).deriv.symm.trans (deriv_const _ _)
  rw [hc.deriv]
  apply Complex.ext
  · exact hRe
  · exact hIm


/-- When the sequence has no positive layer the linear datum on a fine
bond is that fine bond itself, so the criticality tests are all zero. -/
theorem retained_critical_zero_depth (hG : G.LieInput) (U : Cfg) (hk : S.k = 0) :
    CriticalField S hG U := by
  intro A _ hQ
  have hΩ : S.toDomSeq.Ω 1 = ∅ := S.toDomSeq.Ω_empty (by rw [S.toDomSeq_k, hk]; decide)
  have hA : A = 0 := by
    funext i x
    have hx : (i, x) ∉ RetainedVariational.supportInteriorBonds S := by
      simp [RetainedVariational.supportInteriorBonds, hΩ]
    have h := RetainedVariational.support_Qseq_exterior S U A i x hx
    rw [hQ] at h
    exact h.symm
  rw [hA, map_zero, LinearMap.zero_apply]

end

end CoreLean.WalkLocal