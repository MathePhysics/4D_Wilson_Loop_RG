module

public import CoreLean.RetainedMinimalOrbitComparison

@[expose] public section

/-! # `thm:minimiser`(ii): the minimal configurations are critical (the final truncation)

Proof of `thm:minimiser`(i)–(iii), the end: "Conversely, if `W ∈ 𝔘(a^v₀) ∩ 𝔙(V)` is minimal, then `A(W) = A(U)`, so that
`F(B_W) = F(B_*)` in the chain of the paragraph on minimality, and `B_W = B_*` by the strict inequality of
Lemma `lem:slice-convexity`. Hence `W'^{u⁻¹} = e^{ia₀A_*}U_♭ = U'^{u_*⁻¹}`, so that `W` is a gauge transform of the
critical configuration `U'` and is critical (Lemma `lem:problem-covariance`)."

With the hypotheses of `retained_minimal_orbit_global_comparison` and a critical regular candidate
`U' = retainedMinimalOrbitCandidate d V v`, every minimal `W` is a gauge transform of `U'` by a `G`-valued
transformation, and so critical (`retained_minimal_orbit_minimal_critical`). The point `B_W` of the slice is that of
`retained_minimal_orbit_competitor_slice`, whose steps are repeated here to keep the representation
`W'^{u⁻¹} = e^{ia₀A}U`, `A` the transform of `B_W`; the strict minimum of the slice action
(`RetainedCriticalSliceMinimumAt`) forces `B_W = B_*`.
* `cfg_gauge_gauge`, `retained_minimal_orbit_minimal_critical`. -/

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

omit [NeZero N] in
lemma cfg_gauge_gauge {n : ℕ} [NeZero n] (U : Config N n) (a b : Site n → Matˣ) :
    (U.gauge a).gauge b = U.gauge (fun z => b z * a z) := by
  funext μ z
  simp only [Config.gauge, mul_inv_rev]
  group

omit [NeZero N] in
lemma cfg_gauge_one {n : ℕ} [NeZero n] (U : Config N n) : U.gauge (fun _ => 1) = U := by
  funext μ z; simp [Config.gauge]

/-- **A minimal configuration is critical** (the final truncation). -/
theorem retained_minimal_orbit_minimal_critical (hG : G.LieInput)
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
    (hReal : ∀ c, constraintField S .mean (gaugeLayerData S V v) (layerData S U) c ∈ G.lie)
    (hCandReg : RegularField S hG (retainedMinimalOrbitCandidate d V v) aV0)
    (hCandCrit : CriticalField S hG (retainedMinimalOrbitCandidate d V v))
    {W : Cfg} (hWmin : MinimalField S hG aV0 V W) : CriticalField S hG W := by
  let V' := gaugeLayerData S V v
  let b₀ := constraintField S .mean V' (layerData S U)
  let b : Rows := fun c => b₀ c.val
  let A₀ := retainedCriticalSolution d b
  let U' := retainedMinimalOrbitCandidate d V v
  obtain ⟨hEq, _, _, hp, _, _, hData, _⟩ := hNearby
  -- the candidate lies in the fibre and its action is that of the centre of the slice
  have hUData : U' ∈ DataFibre S G V := by
    change constraintChartMove S U A₀ ∈ DataFibre S G (gaugeLayerData S V v) at hData
    have h := DataFibre.gauge hData (fun x => G.carrier.inv_mem (hv x))
    rw [gaugeLayerData_inv] at h
    exact h
  have hCentre :
      (action U').re = retainedCriticalSliceAction d (retainedCriticalSliceCentre d b) := by
    change (action ((constraintChartMove S U A₀).gauge (fun x => (v x)⁻¹))).re = _
    rw [action_gauge, constraintChartMove_action]
    change (action (AverageHolo.moveC U (aC S • A₀))).re =
      (action (AverageHolo.moveC U (aC S • retainedCriticalSolutionOne d b))).re
    change A₀ = retainedCriticalSolutionOne d b at hEq
    rw [hEq]
  have hLift' : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄ := by
    change B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) (fun c => b₀ c.val) ≤ a₄
    rw [retained_critical_torus_layer_norm b₀]
    exact hLift.trans (by linarith)
  obtain ⟨_, hStrict⟩ := hMinimum b (fun c => hReal c.val) hLift'
  -- the point of the slice of `W`, with the representation of `W`
  have hWv : W.gauge v ∈ DataFibre S G V' := DataFibre.gauge hWmin.1 hv
  obtain ⟨g, hg, hWX, hWReg⟩ := minimal_orbit_axial hG hComplex hRM hGauge hRegU
    (hWmin.2.1.gauge hComplex v hv) hWv
  obtain ⟨u, A, hu, _, hA, hMove, hLandauA, hBounds, hRel⟩ := hLandau _ hWX hWReg hg.2.2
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
  have hBK : B ∈ retainedCriticalSlice hG U a₄ b := ⟨hB, hQB.trans hQ, hLandauB, hRadius⟩
  have hAct : (action W).re = retainedCriticalSliceAction d B := by
    calc
      (action W).re = (action (W.gauge v)).re := congrArg Complex.re (action_gauge W v).symm
      _ = (action ((W.gauge v).gauge g)).re := congrArg Complex.re (action_gauge (W.gauge v) g).symm
      _ = (action (((W.gauge v).gauge g).gauge (fun x => (u x)⁻¹))).re :=
        congrArg Complex.re (action_gauge ((W.gauge v).gauge g) (fun x => (u x)⁻¹)).symm
      _ = (action (AverageHolo.moveC U (aC S • A))).re := congrArg (fun F => (action F).re) hMove
      _ = retainedCriticalSliceAction d B := by
        change (action (AverageHolo.moveC U (aC S • A))).re =
          (action (AverageHolo.moveC U (aC S • retainedCriticalTransform d B))).re
        rw [hTB]
  -- the strict minimum: `B = B_*`
  have hle : retainedCriticalSliceAction d B ≤
      retainedCriticalSliceAction d (retainedCriticalSliceCentre d b) := by
    rw [← hAct, ← hCentre]
    exact hWmin.2.2 U' hUData hCandReg
  have hBc : B = retainedCriticalSliceCentre d b := by
    by_contra h
    exact absurd (hStrict B hBK h) (not_lt.2 hle)
  -- `W` is a gauge transform of the candidate
  have hAeq : A = A₀ := by
    rw [← hTB, hBc]
    change retainedCriticalSolutionOne d b = A₀
    exact hEq.symm
  obtain ⟨p, hpdef⟩ : ∃ p, p = principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A₀)) :=
    ⟨_, rfl⟩
  have hcm : constraintChartMove S U A₀ = (AverageHolo.moveC U (aC S • A₀)).gauge p := by rw [hpdef]; rfl
  have hU'rep : U' = W.gauge (fun z => (v z)⁻¹ * (p z * ((u z)⁻¹ * (g z * v z)))) := by
    change (constraintChartMove S U A₀).gauge (fun x => (v x)⁻¹) = _
    rw [hcm, ← hAeq, ← hMove, cfg_gauge_gauge, cfg_gauge_gauge, cfg_gauge_gauge, cfg_gauge_gauge]
    simp only [mul_assoc]
  have hpG : ∀ z, p z ∈ G.carrier := fun z => by
    rw [hpdef]
    change A₀ = retainedCriticalSolutionOne d b at hEq
    exact hp z
  have hwG : ∀ z, ((v z)⁻¹ * (p z * ((u z)⁻¹ * (g z * v z))))⁻¹ ∈ G.carrier := fun z =>
    G.carrier.inv_mem (G.carrier.mul_mem (G.carrier.inv_mem (hv z)) (G.carrier.mul_mem (hpG z)
      (G.carrier.mul_mem (G.carrier.inv_mem (hu z)) (G.carrier.mul_mem (hg.1 z) (hv z)))))
  have hWeq : W = U'.gauge (fun z => ((v z)⁻¹ * (p z * ((u z)⁻¹ * (g z * v z))))⁻¹) := by
    rw [hU'rep, cfg_gauge_gauge]
    conv_lhs => rw [← cfg_gauge_one W]
    congr 1
    funext z
    group
  rw [hWeq]
  exact hGauge.critical U' hCandReg hCandCrit _ hwG

end

end CoreLean.RetainedVariational
