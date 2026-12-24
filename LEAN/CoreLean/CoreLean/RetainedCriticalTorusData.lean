module

public import CoreLean.RetainedDivergenceFixedReconstruction
public import CoreLean.RetainedCriticalConfigurationsStatement
public import CoreLean.RetainedLinearisingOperators

@[expose] public section

/-! Transport between all torus bonds and the same bonds in the full
Dirichlet chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SFBounds BlockFormDirichlet RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)

/-- The whole-torus Dirichlet chart retains every layer bond. -/
def retainedCriticalTorusRow (c : LBond S) : retainedLayerBonds S Ω :=
  ⟨c, Set.mem_univ _, Set.mem_univ _⟩

theorem retained_critical_torus_layer_extend (b : Rows) (c : LBond S) :
    retainedLayerExtendL Ω b c = b (retainedCriticalTorusRow c) := by
  rw [retainedLayerExtendL_eq]
  exact dite_eq_left (retainedCriticalTorusRow c).property

omit [NeZero N] in
/-- Restriction to the whole-torus chart preserves the unweighted layer norm. -/
theorem retained_critical_torus_layer_norm (b : LBond S → Mat) :
    retainedLinearisingLayerNorm Ω (fun _ => 1) (fun c => b c.val) =
      sSup (Set.range fun c : LBond S => c.ac * ‖b c‖) := by
  unfold retainedLinearisingLayerNorm
  simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul]
  congr 1
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    exact Set.mem_range_self c.val
  · rintro ⟨c, rfl⟩
    exact ⟨retainedCriticalTorusRow c, rfl⟩

omit [NeZero N] in
/-- The physical relative average and its restriction use the same
full sequence average and the same nonlinear remainder. -/
theorem retained_critical_torus_constraint (U : Cfg) (A : Forms) (c : retainedLayerBonds S Ω) :
    retainedLinearisingConstraint Ω U A c = relativeAverage S U A c.val := rfl

omit [NeZero N] in
theorem critical_value_only_current (V : Cfg) (p : Forms) :
    landauDivergenceCurrent V 0 0 p = p := by
  funext i x
  simp [landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]

omit [NeZero N] in
private theorem critical_local_holder_zero (V : Cfg) (y : Site (SequenceAverages.N0 S))
    {ι : Type*} (β γ : ℝ) (hγ : 0 ≤ γ) :
    Transports.LocalHolder S.toDomSeq V y (fun _ : ι => (0 : Site (SequenceAverages.N0 S) → Mat)) β γ := by
  refine ⟨0, 0, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · simpa using hγ
  · intro x hx i
    simp
  · intro x x' path hx hx' hPath hDist hBound i
    simp [Ad]

omit [NeZero N] in
/-- At the real pair the current may be used as the value term of
the divergence-form witness, with zero tensor and scalar terms. -/
theorem retained_critical_current_as_value (hG : G.LieInput) (U : Cfg) (β γ : ℝ)
    (hγ : 0 ≤ γ) (hJ : ∀ i x, current (aC S) hG U i x ∈ G.lieC)
    (hJbound : ∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ γ) :
    RetainedPairDivergenceWitness G U (current (aC S) hG U) β γ 0 0 (current (aC S) hG U) := by
  refine ⟨fun _ _ _ => (GaugeGroup.lieCSubmodule hG).zero_mem, ?_,
    fun _ => (GaugeGroup.lieCSubmodule hG).zero_mem, hJ, (critical_value_only_current U _).symm,
    ?_, ?_, hJbound⟩
  · intro i j x
    simp
  · intro y
    simpa only [Pi.zero_apply, smul_zero] using critical_local_holder_zero U y (ι := Fin 4 × Fin 4) β γ hγ
  · intro y
    simpa only [Pi.zero_apply, smul_zero] using critical_local_holder_zero U y (ι := Unit) β γ hγ

/-- The point-24 value bounds at the same chosen two fixed points and
reconstructions used in the critical theorem. -/
structure RetainedCriticalSolutionEstimates {hG : G.LieInput}
    {U : Config N (SequenceAverages.N0 S)} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (γ : ℝ) : Prop where
  fixed : ∀ A : lieForms hG, landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
    let n := landauFieldNorm U (fun _ => 1)
    n (d.F₀ A) ≤ C₆ * (γ + n A.val^2) ∧ n (d.F₁ A) ≤ C₆ * (γ + n A.val^2)
  reconstruction : ∀ b : Rows, (∀ c, b c ∈ G.lieC) →
    let nb := retainedLinearisingLayerNorm Ω (fun _ => 1) b
    d.B * nb ≤ a₄ →
    landauFieldNorm U (fun _ => 1) (retainedCriticalSolution d b) ≤ C₆ * (γ + nb) ∧
    landauFieldNorm U (fun _ => 1) (retainedCriticalSolutionOne d b) ≤ C₆ * (γ + nb)

/-- Holomorphy of both selected physical reconstructions on their
common Lie-valued data chart. -/
def RetainedCriticalSolutionsAnalytic {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) : Prop :=
  ∀ b : Rows, (∀ c, b c ∈ G.lieC) →
    d.B * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄ →
    AnalyticAt ℂ (retainedCriticalSolution d) b ∧ AnalyticAt ℂ (retainedCriticalSolutionOne d) b

/-- Extract the estimates and analytic reconstructions at the physical point-24 chart. -/
theorem retained_critical_solution_data_with_analytic_estimates (hG : G.LieInput) (U : Cfg)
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
      d.B = B ∧ d.θ = θ ∧ d.c₄ = c₄ ∧ d.κ = κ ∧ d.κ' = κ' ∧ RetainedCriticalSolutionEstimates d γ ∧ RetainedCriticalSolutionsAnalytic d := by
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
    critical_value_only_current _ _
  obtain ⟨F₀, F₁, hBalls, hRec⟩ := hF hγ
  rw [hJ, hMove] at hLin hBalls hRec
  rw [hJ] at hBase
  let d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ :=
    ⟨B, θ, c₄, κ, κ', fun A => D ((0, 0, 0, J), A),
      fun A => F₀ ((0, 0, 0, J), A), fun A => F₁ ((0, 0, 0, J), A),
      hαγ.trans hγ, hr, hLin, hBase, hLift, fun A hA => ⟨(hBalls A hA).1, (hBalls A hA).2.1⟩⟩
  refine ⟨d, rfl, rfl, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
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
      simp only [Function.comp_def, hMove, critical_value_only_current] at hSlice
      exact hSlice
    · have hSlice := h₁.comp hParam
      simp only [Function.comp_def, hMove, critical_value_only_current] at hSlice
      exact hSlice

theorem retained_critical_solution_data_with_estimates (hG : G.LieInput) (U : Cfg)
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
      d.B = B ∧ d.θ = θ ∧ d.c₄ = c₄ ∧ d.κ = κ ∧ d.κ' = κ' ∧ RetainedCriticalSolutionEstimates d γ := by
  obtain ⟨d, hB, hθ, hc₄, hκ, hκ', hEst, _⟩ :=
    retained_critical_solution_data_with_analytic_estimates hG U hαγ hγ hr hLift hFixed
  exact ⟨d, hB, hθ, hc₄, hκ, hκ', hEst⟩

/-- The exact two pointwise solutions at the unperturbed physical pair. -/
theorem retained_critical_solution_data_of_fixed_points (hG : G.LieInput) (U : Cfg)
    {β α₀ γ B θ c₄ κ κ' a₃' a₄ C₄ C₆ B_H : ℝ}
    (hαγ : α₀ ≤ γ) (hγ : γ ≤ a₄ / C₆)
    (hr : 2 * a₄ < retainedLinearisingRadius S.L c₄ κ κ' B)
    (hLift : ∀ b : Rows, (∀ c, b c ∈ G.lieC) →
      let nb := B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b
      landauFieldNorm U (fun _ => 1) (retainedCriticalLiftZero hG U b) ≤ nb ∧
      landauFieldNorm U (fun _ => 1) (retainedCriticalLiftOne hG U b) ≤ nb)
    (hFixed : RetainedDivergenceFixedPointsAt hG Ω U 0 0 0 (current (aC S) hG U)
      β γ B θ c₄ κ κ' a₃' a₄ C₄ C₆) :
    Nonempty (RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) := by
  obtain ⟨d, _⟩ := retained_critical_solution_data_with_estimates hG U hαγ hγ hr hLift hFixed
  exact ⟨d⟩

end

end CoreLean.WalkLocal