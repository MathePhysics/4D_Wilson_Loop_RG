module

public import CoreLean.RAF31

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
local notation "Ω" => (Set.univ : Set Torus)
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **The conclusions (a)–(c) of `prop:action-fluctuation`** at the chart `d` of `U`, for the constraint field `b` and a
minimal configuration `U_n`: `A(U_n) = A(e^{ia₀𝓗(b)}U) = A(U) + ⟨H₁b, J⟩ + ½⟨H₁b, ΓH₁b⟩ + 𝖶(b)`, `𝖶` holomorphic at
`0` and vanishing to the third order there. -/
def ActionFluctuationConclusion (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (Un : Cfg) (b : Rows) : Prop :=
  action Un = action (AverageHolo.moveC U (aC S • retainedCriticalSolution d b)) ∧
  action Un = action U + (linPart hG U b + quadPart hG U b + Wfun hG d b) ∧
  AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d)

/-- `𝖶` is holomorphic at `0` and vanishes to the third order there (RAF21 in the form of `Wfun`). -/
theorem potential_order_chart (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hConf : RetainedCriticalConfigurationsConclusion d a₅ B₅) (hCrit : CriticalField S hG U)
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
    (pairCLM S) (LinearMap.toContinuousLinearMap (GammaOp hG U))
  have hWeq : (fun b : Rows =>
      (1 / 2 : ℂ) * pairCLM S (d.F₁ (liftProj hG U b))
        ((LinearMap.toContinuousLinearMap (GammaOp hG U)) (d.F₁ (liftProj hG U b))) +
      retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
        (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) = Wfun hG d := by
    funext b
    simp only [pairCLM_apply, LinearMap.coe_toContinuousLinearMap', liftProj_apply, Wfun]
  rw [hWeq] at hWo
  exact hWo

/-- **`prop:action-fluctuation` (a)–(c) at a fixed chart.** -/
theorem action_fluctuation_chart_d {hG : G.LieInput} {U : Cfg} {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ B₁ δ₁ : ℝ}
    (d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆)
    (hConf : RetainedCriticalConfigurationsConclusion d a₅ B₅) (hCrit : CriticalField S hG U)
    (hFunc : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D)
    (hPot : RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val))
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U))
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U (current (aC S) hG U)) (ΩD := Ω))))
    (hFl : RetainedFluctuationClaims hG Ω U 0 (current (aC S) hG U) B₁ δ₁)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    (hΔ₂ : ∀ A C : Forms, pairForm1 (aC S) (dirichletDelta2 hG Ω U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG Ω U (current (aC S) hG U) C))
    (hFA : RetainedFixedOneAnalytic d) (ha₄ : 0 < a₄)
    (hV : NearbyClause hG S d α Cpf a₅ B₅ c₄ cb CJ)
    (V : LBond S → GLN) (hVG : ∀ c, V c ∈ G.carrier) (hDef : RetainedNearbyConstraintDefined S V (layerData S U))
    (hb5 : nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ a₅)
    (hb4 : B_H * nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ a₄)
    (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) ≤ cb)
    (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) *
      (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) ≤ 1)
    {L m₁ R₂ : ℕ} {aV0 aV1 B₃ ε : ℝ} {CI : ℝ → ℝ} (hOrb : RetainedMinimalOrbitAt hG S L m₁ R₂ aV0 aV1 B₃ ε V CI)
    (hreg : (1 + CJ) * (1 + 10 * B₅) *
      (Cpf * α + nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U))) ≤ aV0)
    {Un : Cfg} (hUn : MinimalField S hG aV0 V Un) :
    ActionFluctuationConclusion hG d Un (fun c => principalConstraintField S V (layerData S U) c.val) := by
  set 𝔟 := principalConstraintField S V (layerData S U) with h𝔟
  obtain ⟨he, hreal, hconc⟩ := hV V hVG hDef hb5 hs1 hs2 hs3
  have hA : action Un = action (AverageHolo.moveC U (aC S • retainedCriticalSolution d (fun c => 𝔟 c.val))) := by
    have h := action_fluctuation_minimiser hOrb hconc hreg hUn
    rw [h, ← he]
  have hRow : retainedLinearisingLayerNorm Ω (fun _ => 1) (fun c : retainedLayerBonds S Ω => 𝔟 c.val) =
      nearbyCriticalLayerNorm S 𝔟 := retained_critical_torus_layer_norm 𝔟
  have hB := action_fluctuation_at hG d hConf hCrit hFunc hCurrent hUnits hFine hLayer hFl hQc hΔ₂
    (fun c => 𝔟 c.val) (fun c => hreal c.val) (hRow.trans_le hb5) (by rw [hRow]; exact hb4)
  refine ⟨hA, ?_, potential_order_chart hG d hConf hCrit hPot hFA ha₄⟩
  rw [hA, hB, linPart_apply, quadPart, Wfun, GammaOp]
  ring

end

end RetainedUnit
end CoreLean
