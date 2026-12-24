module

public import CoreLean.RAF10
public import CoreLean.RAF13
public import CoreLean.RAF22

@[expose] public section

/-! # `prop:action-fluctuation`, RAF23: the statements (a)–(c) at a sequence with a critical background

At a sequence `S`, a critical regular `U` with the clauses of the chart (`RetainedNearbyCriticalPairFAt`, RAF12), the
symmetry of `Δ^{(2)}`, and data `V` whose constraint field `𝔟 = 𝖻(V, V(U))` satisfies the conditions of
`lem:nearby-critical` and `B_H‖𝔟‖ ≤ a₄`, and a minimal configuration `U_n` for `V` with the orbit of `thm:minimiser`:
(a) `A(U_n) = A(e^{ia₀𝓗(𝔟)}U)`; (b) `eq:action-fluctuation`; (c) `𝖶` holomorphic at `0`, vanishing to the third order.
(a) is `action_fluctuation_minimiser` (RAF10), (b) is `action_fluctuation_at` (RAF22), (c) is
`fluctuation_potential_order` (RAF21) with the pairing and `Γ` as continuous maps.
* `pairCLM`, `action_fluctuation_pair`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RetainedInteriorStraddling WalkLocal
open PairConcrete BlockFormDirichlet CompressedInverse SequenceOperators ConcretePairing SFBounds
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

/-- The pairing `⟨·, ·⟩` at `a₀` as a continuous bilinear map. -/
def pairCLM (S : SeqDom) : Forms →L[ℂ] Forms →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Forms →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (Forms →L[ℂ] ℂ)).toLinearMap ∘ₗ pairForm1 (aC S))

omit [NeZero N] in
theorem pairCLM_apply (X Y : Forms) : pairCLM S X Y = pairForm1 (aC S) X Y := rfl

theorem liftProj_apply (hG : G.LieInput) (U : Cfg) (b : Rows) :
    liftProj hG U b = retainedLieProjection hG (retainedCriticalLiftOne hG U b) := rfl

/-- **`prop:action-fluctuation` (a)–(c) at a sequence with a critical background.** -/
theorem action_fluctuation_pair {hG : G.LieInput} {U : Cfg} {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG S U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hCrit : CriticalField S hG U)
    (hΔ₂ : ∀ A C : Forms, pairForm1 (aC S) (dirichletDelta2 hG Ω U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG Ω U (current (aC S) hG U) C))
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
    {Un : Cfg} (hUn : MinimalField S hG aV0 V Un) (ha₄ : 0 < a₄) :
    ∃ d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆,
      action Un = action (AverageHolo.moveC U (aC S •
        retainedCriticalSolution d (fun c => principalConstraintField S V (layerData S U) c.val))) ∧
      action Un = action U +
        pairForm1 (aC S) (retainedCriticalLiftOne hG U (fun c => principalConstraintField S V (layerData S U) c.val))
          (current (aC S) hG U) +
        (1 / 2 : ℂ) * pairForm1 (aC S)
          (retainedCriticalLiftOne hG U (fun c => principalConstraintField S V (layerData S U) c.val))
          ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
            dirichletDelta2pi hG Ω U (current (aC S) hG U))
            (retainedCriticalLiftOne hG U (fun c => principalConstraintField S V (layerData S U) c.val))) +
        ((1 / 2 : ℂ) * pairForm1 (aC S)
            (d.F₁ (liftProj hG U (fun c => principalConstraintField S V (layerData S U) c.val)))
            ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
              dirichletDelta2pi hG Ω U (current (aC S) hG U))
              (d.F₁ (liftProj hG U (fun c => principalConstraintField S V (layerData S U) c.val)))) +
          retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
            (d.F₁ (liftProj hG U (fun c => principalConstraintField S V (layerData S U) c.val)) +
              retainedCriticalLiftOne hG U (fun c => principalConstraintField S V (layerData S U) c.val))) ∧
      AnalyticAt ℂ (fun b : Rows =>
        (1 / 2 : ℂ) * pairForm1 (aC S) (d.F₁ (liftProj hG U b))
          ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
            dirichletDelta2pi hG Ω U (current (aC S) hG U)) (d.F₁ (liftProj hG U b))) +
        retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
          (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) 0 ∧
      RetainedPotentialCubic (fun b : Rows =>
        (1 / 2 : ℂ) * pairForm1 (aC S) (d.F₁ (liftProj hG U b))
          ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
            dirichletDelta2pi hG Ω U (current (aC S) hG U)) (d.F₁ (liftProj hG U b))) +
        retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
          (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) := by
  obtain ⟨d, hconf, -, -, hFunc, hPot, hInv, hCur, hFine, hLay, -, -, ⟨B₁, δ₁, hFl⟩, hQc, hFA, hV⟩ := hPair
  refine ⟨d, ?_⟩
  set 𝔟 := principalConstraintField S V (layerData S U) with h𝔟
  obtain ⟨he, hreal, hconc⟩ := hV V hVG hDef hb5 hs1 hs2 hs3
  -- (a)
  have hA : action Un = action (AverageHolo.moveC U (aC S • retainedCriticalSolution d (fun c => 𝔟 c.val))) := by
    have h := action_fluctuation_minimiser hOrb hconc hreg hUn
    rw [h, ← he]
  -- the norms of the row
  have hRow : retainedLinearisingLayerNorm Ω (fun _ => 1) (fun c : retainedLayerBonds S Ω => 𝔟 c.val) =
      nearbyCriticalLayerNorm S 𝔟 := retained_critical_torus_layer_norm 𝔟
  -- (b)
  have hB := action_fluctuation_at hG d hconf hCrit hFunc hCur hInv hFine hLay hFl hQc hΔ₂
    (fun c => 𝔟 c.val) (fun c => hreal c.val) (hRow.trans_le hb5) (by rw [hRow]; exact hb4)
  -- (c)
  have hr0 : (0 : Lie[hG]) ∈ {A : Lie[hG] | landauValueNorm (fun _ => 1) (-1) (A : Forms) <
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
  have hC := fluctuation_potential_order hG d ha₄ hFA (hconf.2.2 hCrit).1 hPot hr0 (pairCLM S)
    (LinearMap.toContinuousLinearMap
      (hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
        dirichletDelta2pi hG Ω U (current (aC S) hG U)))
  simp only [pairCLM_apply, LinearMap.coe_toContinuousLinearMap'] at hC
  refine ⟨hA, ?_, hC.1, hC.2⟩
  rw [hA, liftProj_apply]
  exact hB

end

end RetainedUnit
end CoreLean
