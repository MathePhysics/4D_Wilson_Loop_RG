import CoreLean.RetainedCriticalTorusData

/-! # `prop:action-fluctuation`, RAF11a: the first fixed point is analytic, with its equation near each point

`RetainedCriticalSolutionData` records the two fixed points `d.F₀`, `d.F₁` of `prop:divergence-fixed-points` but not their
analyticity, which `RetainedDivergenceFixedPointsAt` gives (`AnalyticAt ℂ F₁ (q₀, A)`, and the fixed-point equation
eventually near `(q₀, A)`). `retained_critical_solution_data_with_fixed_analytic` is the proof of
`retained_critical_solution_data_with_analytic_estimates` (RetainedCriticalTorusData) with `RetainedFixedOneAnalytic d`
exported as well: for `n(A) ≤ a₄`, `A ↦ d.F₁ A` is analytic at `A` and `Φ₁(B)(proj d.F₁ B) = d.F₁ B` for `B` near `A`.
* `RetainedFixedOneAnalytic`, `retained_critical_solution_data_with_fixed_analytic`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SFBounds BlockFormDirichlet RetainedGauge
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

omit [NeZero N] in
private theorem critical_value_only_current' (V : Cfg) (p : Forms) :
    landauDivergenceCurrent V 0 0 p = p := by
  funext i x
  simp [landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]

/-- The first fixed point is analytic on the ball, with its equation near each point. -/
def RetainedFixedOneAnalytic {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) : Prop :=
  ∀ A : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
    AnalyticAt ℂ d.F₁ A ∧
    ∀ᶠ B in 𝓝 A, retainedDivergenceFixedMapOne hG Ω U (current (aC S) hG U) d.D B
      (retainedLieProjection hG (d.F₁ B)) = d.F₁ B

/-- Extract the estimates and analytic reconstructions at the physical point-24 chart. -/
theorem retained_critical_solution_data_with_fixed_analytic (hG : G.LieInput) (U : Cfg)
    {β α₀ γ B θ c₄ κ κ' a₃' a₄ C₄ C₆ B_H : ℝ}
    (hαγ : α₀ ≤ γ) (hγ : γ ≤ a₄ / C₆)
    (hr : 2 * a₄ < retainedLinearisingRadius S.L c₄ κ κ' B)
    (hLift : ∀ b : Rows, (∀ c, b c ∈ G.lieC) →
      let nb := B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b
      landauFieldNorm U (fun _ => 1) (retainedCriticalLiftZero hG U b) ≤ nb ∧
      landauFieldNorm U (fun _ => 1) (retainedCriticalLiftOne hG U b) ≤ nb)
    (hFixed : RetainedDivergenceFixedPointsAt hG Ω U 0 0 0 (current (aC S) hG U)
      β γ B θ c₄ κ κ' a₃' a₄ C₄ C₆) :
    ∃ d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆,
      d.B = B ∧ d.θ = θ ∧ d.c₄ = c₄ ∧ d.κ = κ ∧ d.κ' = κ' ∧ RetainedCriticalSolutionEstimates d γ ∧
        RetainedCriticalSolutionsAnalytic d ∧ RetainedFixedOneAnalytic d := by
  let J := current (aC S) hG U
  have hMove : AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms)) = U := by
    have hTrunc : truncD S (S.ef ⁻¹' Ω) (0 : Forms) = 0 := by
      funext i x
      unfold truncD
      split <;> rfl
    rw [hTrunc, RelativeAverage.moveC_zero]
  unfold RetainedDivergenceFixedPointsAt at hFixed
  dsimp only at hFixed
  obtain ⟨D, hLin, hBase, _, s₀, s₁, _, hF⟩ := hFixed
  have hJ : landauDivergenceCurrent (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms))) 0 0 J = J :=
    critical_value_only_current' _ _
  obtain ⟨F₀, F₁, hBalls, hRec⟩ := hF hγ
  rw [hJ, hMove] at hLin hBalls hRec
  rw [hJ] at hBase
  let d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ :=
    ⟨B, θ, c₄, κ, κ', fun A => D ((0, 0, 0, J), A),
      fun A => F₀ ((0, 0, 0, J), A), fun A => F₁ ((0, 0, 0, J), A),
      hαγ.trans hγ, hr, hLin, hBase, hLift, fun A hA => ⟨(hBalls A hA).1, (hBalls A hA).2.1⟩⟩
  refine ⟨d, rfl, rfl, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨_, _, _, _, _, _, _, h₀, h₁⟩ := hBalls A hA
    exact ⟨(retainedDivergenceFixedResponse_field_le U β (d.F₀ A)).trans h₀,
      (retainedDivergenceFixedResponse_field_le U β (d.F₁ A)).trans h₁⟩
  · intro b hb nb hB
    obtain ⟨_, _, _, h₀, h₁⟩ := hRec b hb hB
    exact ⟨(retainedDivergenceFixedResponse_field_le U β (retainedCriticalSolution d b)).trans h₀,
      (retainedDivergenceFixedResponse_field_le U β (retainedCriticalSolutionOne d b)).trans h₁⟩
  · intro b hb hB
    obtain ⟨h₀, h₁, _, _, _⟩ := hRec b hb hB
    let q₀ : Forms × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms := (0,0,0,J)
    have hParam : AnalyticAt ℂ (fun ν : Rows => (q₀,ν)) b :=
      analyticAt_const.prod analyticAt_id
    constructor
    · have hSlice := h₀.comp hParam
      simp only [Function.comp_def, hMove, critical_value_only_current'] at hSlice
      exact hSlice
    · have hSlice := h₁.comp hParam
      simp only [Function.comp_def, hMove, critical_value_only_current'] at hSlice
      exact hSlice
  · intro A hA
    obtain ⟨_, _, _, hAn1, _, hEv1, _, _, _⟩ := hBalls A hA
    let q₀ : Forms × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms := (0,0,0,J)
    have hParam : AnalyticAt ℂ (fun B : lieForms (n := SequenceAverages.N0 S) hG => (q₀, B)) A :=
      analyticAt_const.prod analyticAt_id
    refine ⟨hAn1.comp hParam, ?_⟩
    have hT : Tendsto (fun B : lieForms (n := SequenceAverages.N0 S) hG => (q₀, B)) (𝓝 A) (𝓝 (q₀, A)) :=
      hParam.continuousAt.tendsto
    filter_upwards [hT.eventually hEv1] with B hB
    rw [hMove, critical_value_only_current'] at hB
    exact hB


end

end CoreLean.WalkLocal
