module

public import CoreLean.WalkProductSetup
public import CoreLean.UnitLatticeIVLandau
public import CoreLean.RAF27
public import CoreLean.RAF28
public import CoreLean.SupportActionDifference

@[expose] public section

/-! # `prop:action-fluctuation`, RAF32: (a)–(c) at one chart for all data

The statements (a)–(c) of `prop:action-fluctuation` at a fixed chart `d` of the critical background `U` (the core:
"the functions of Section `sec:critical-point` … at the pair `(U_{n+1}, J(U_{n+1}))`", one chart for all `B'`):
for data `V` under the conditions of `lem:nearby-critical`, with the orbit of `thm:minimiser`, and a minimal `U_n`,
(a) `A(U_n) = A(e^{ia₀𝓗(𝔟)}U)`, (b) `A(U_n) = A(U) + ⟨H₁𝔟, J⟩ + ½⟨H₁𝔟, ΓH₁𝔟⟩ + 𝖶(𝔟)`, (c) `𝖶` holomorphic at `0`
and vanishing to the third order there.
* `ActionFluctuationConclusion`, `potential_order_chart`, `action_fluctuation_chart_d`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **The conclusions (a)–(c) of `prop:action-fluctuation`** at the chart `d` of `U`, for the constraint field `b` and a
minimal configuration `U_n` of the support `W`: `A(U_n) = A(e^{ia₀𝓗(b)}U) = A(U) + ⟨H₁b, J⟩ + ½⟨H₁b, ΓH₁b⟩ + 𝖶(b)`, with the
actions of the support, `𝖶` holomorphic at `0` and vanishing to the third order there. -/
def ActionFluctuationConclusion (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (W : Set (Site (SequenceAverages.N0 S))) (Un : Cfg)
    (b : Rows) : Prop :=
  actionOn S W Un = actionOn S W (AverageHolo.moveC U (aC S • retainedCriticalSolution d b)) ∧
  actionOn S W Un = actionOn S W U + (linPart hG U b + quadPart hG U b + Wfun hG d b) ∧
  AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d)

/-- `𝖶` is holomorphic at `0` and vanishes to the third order there (RAF21 in the form of `Wfun`). -/
theorem potential_order_chart (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (hConf : RetainedPlaquetteCriticalSupportedConclusion hG Ω U d.D d.F₀ d.F₁ (α₀) a₅ B₅)
    (hCrit : SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) U))
    (hPot : RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val))
    (hFA : RetainedFixedOneAnalytic d) (ha₄ : 0 < a₄) :
    AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d) := by
  have hn0 : (0 : Lie[hG]) ∈ {A : Lie[hG] | landauValueNorm (fun _ => 1) (-1) (A : Forms) <
      retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B} := by
    have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
      rw [← retainedDivergenceFixedFieldEquiv_norm hG U, ContinuousLinearEquiv.map_zero, norm_zero]
    have h0 : landauValueNorm (fun _ => 1) (-1) ((0 : Lie[hG]) : Forms) ≤
        landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) := le_max_left _ _
    rw [hn] at h0
    have h2 : (0 : ℝ) < retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B := by
      have := d.argument_small
      linarith
    exact lt_of_le_of_lt h0 h2
  have hWo := fluctuation_potential_order hG d ha₄ hFA (hConf.2.2 hCrit).1 hPot hn0
    (pairCLM S) (LinearMap.toContinuousLinearMap (GammaOp hG Ω U))
  have hWeq : (fun b : Rows =>
      (1 / 2 : ℂ) * pairCLM S (d.F₁ (liftProj hG U b))
        ((LinearMap.toContinuousLinearMap (GammaOp hG Ω U)) (d.F₁ (liftProj hG U b))) +
      retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
        (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) = Wfun hG d := by
    funext b
    simp only [pairCLM_apply, LinearMap.coe_toContinuousLinearMap', liftProj_apply, Wfun]
  rw [hWeq] at hWo
  exact hWo

/-- **`prop:action-fluctuation` (a)–(c) at a fixed chart.** -/
theorem action_fluctuation_chart_d {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (hConf : RetainedPlaquetteCriticalSupportedConclusion hG Ω U d.D d.F₀ d.F₁ (α₀) a₅ B₅)
    (hCrit : SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) U))
    (hFunc : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D)
    (hPot : RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val))
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U))
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U (current (aC S) hG U)) (ΩD := Ω))))
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hCQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    (hΔ₂ : ∀ A C : Forms, pairForm1 (aC S) (dirichletDelta2 hG Ω U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG Ω U (current (aC S) hG U) C))
    (hFA : RetainedFixedOneAnalytic d) (ha₄ : 0 < a₄) (hUG : LatticeKappa.IsGField G U)
    {W : Set (Site (SequenceAverages.N0 S))}
    (hW : ∀ x, ∀ y ∈ S.ef ⁻¹' Ω, dist (S.ef x) (S.ef y) ≤ 3 * sp S.L S.k 0 → x ∈ W)
    (b : Rows) (hb : ∀ c, b c ∈ G.lie) (hb5 : retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₅)
    (hb4 : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄) {Un : Cfg}
    (hA : actionOn S W Un = actionOn S W (AverageHolo.moveC U (aC S • retainedCriticalSolution d b))) :
    ActionFluctuationConclusion hG d W Un b := by
  obtain ⟨-, hP, hl, -⟩ := hConf.1 b hb hb5
  have hP' : piF1 hG (S.ef ⁻¹' Ω) (retainedCriticalSolution d b) = retainedCriticalSolution d b := hP
  have hV : LatticeKappa.IsGField G (AverageHolo.moveC U (aC S • retainedCriticalSolution d b)) := fun μ x => by
    rw [← expMul_eq_moveC]
    change expU ((Complex.I * aC S) • retainedCriticalSolution d b μ x) * U μ x ∈ G.carrier
    exact G.carrier.mul_mem ((hl μ x).2 (a0 S)) (hUG μ x)
  have hoff : ∀ μ x, x ∉ bondsOf (S.ef ⁻¹' Ω) μ →
      AverageHolo.moveC U (aC S • retainedCriticalSolution d b) μ x = U μ x := fun μ x hx => by
    simp only [AverageHolo.moveC, Pi.smul_apply, retained_critical_projection_zero_off S hG _ _ hP' μ x hx, smul_zero,
      expU_zero, one_mul]
  have hB := action_fluctuation_at hG d hConf hCrit hFunc hCurrent hUnits hFine hLayer hWide hRM hCQ hQc hΔ₂ b hb hb5 hb4
  have hD := action_sub_eq_actionOn_sub S hUG hV hW hoff
  refine ⟨hA, ?_, potential_order_chart hG d hConf hCrit hPot hFA ha₄⟩
  rw [hA, ← sub_eq_iff_eq_add', ← hD, hB, linPart_apply, quadPart, Wfun, GammaOp]
  ring

end

end RetainedUnit
end CoreLean
