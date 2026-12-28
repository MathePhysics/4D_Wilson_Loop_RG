module

public import CoreLean.RAF21
public import CoreLean.RetainedPlaquetteFieldsGeneral

@[expose] public section

/-! # `prop:action-fluctuation`, RAF22: `eq:action-fluctuation` at a critical background

For the chart `d` of `thm:critical` at a critical `U` and a real constraint field `b` on the layer bonds with
`n_b(b) ≤ a₅` and `B_H n_b(b) ≤ a₄`, the hypotheses of `action_fluctuation_chart` (RAF17) are discharged:
`R D^* 𝓗₁(b) = 0` and `𝓗(b) = 𝓗₁(b)` by `thm:critical`(i) on the wide domain `Ω`; `n(proj 𝔄) = n(𝔄) ≤ B_H n_b(b) ≤ a₄` by the bound of the
lift (`𝔄` takes values in `𝔤^c`, where the projection is the identity); `𝒜₁ + 𝔄` takes values in `𝔤^c`; its norm is at
most `n(𝒜₁) + n(𝔄) ≤ 2a₄`, below the radius of the functional; and `𝔊J = 0` by `thm:critical`(iii).
* `lieProj_lift`, `fixedLift_small`, `action_fluctuation_at`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing CompressedInverse
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- The projection fixes the lift. -/
theorem lieProj_lift (hG : G.LieInput) (U : Cfg) (b : Rows) :
    (retainedLieProjection hG (retainedCriticalLiftOne hG U b)).val = retainedCriticalLiftOne hG U b :=
  piF1_univ_lieC hG (lift_lieC hG U b)

/-- The size conditions of the chart at `b`: `n(proj 𝔄) ≤ a₄`, `𝒜₁ + 𝔄` with values in `𝔤^c`, and
`‖𝒜₁ + 𝔄‖_{∞,(-1)} ≤ 2a₄`. -/
theorem fixedLift_small (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (b : Rows) (hb : ∀ c, b c ∈ G.lieC)
    (hb4 : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄) :
    landauFieldNorm U (fun _ => 1) (retainedLieProjection hG (retainedCriticalLiftOne hG U b)).val ≤ a₄ ∧
    (∀ i x, (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
      retainedCriticalLiftOne hG U b) i x ∈ G.lieC) ∧
    landauValueNorm (fun _ => 1) (-1) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
      retainedCriticalLiftOne hG U b) ≤ 2 * a₄ := by
  have hL := (d.lift_bound b hb).2
  have hA : landauFieldNorm U (fun _ => 1) (retainedLieProjection hG (retainedCriticalLiftOne hG U b)).val ≤ a₄ := by
    rw [lieProj_lift]; exact hL.trans hb4
  have hFix := (d.fixed _ hA).2
  have hW : ∀ i x, d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) i x ∈ G.lieC :=
    fun i x => (mem_lieForms hG).1 hFix.2.2.1 i x
  refine ⟨hA, fun i x => (G.lieCSubmodule hG).add_mem (hW i x) (lift_lieC hG U b i x), ?_⟩
  have h1 := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one)
    (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b))) (retainedCriticalLiftOne hG U b)
  have h2 : landauValueNorm (fun _ => 1) (-1) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
      retainedCriticalLiftOne hG U b) ≤ landauFieldNorm U (fun _ => 1)
        (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) + retainedCriticalLiftOne hG U b) :=
    le_max_left _ _
  linarith [hFix.2.2.2.1]

/-- **`eq:action-fluctuation` at a critical background**: for a real constraint field `b` with `n_b(b) ≤ a₅` and
`B_H n_b(b) ≤ a₄`, `A(e^{ia₀𝓗(b)}U) = A(U) + ⟨𝔄, J⟩ + ½⟨𝔄, Γ𝔄⟩ + 𝖶(b)`, `𝔄 = H₁b`, `𝒜₁ = 𝒜₁(proj 𝔄)`,
`Γ = Δ(U) − Δ'_π − Δ^{(2)}_π`, `𝖶(b) = ½⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + 𝔄)`. -/
theorem action_fluctuation_at (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (hConf : RetainedPlaquetteCriticalSupportedConclusion hG Ω U d.D d.F₀ d.F₁ (α₀) a₅ B₅)
    (hCrit : SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) U))
    (hFunc : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D)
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
    (b : Rows) (hb : ∀ c, b c ∈ G.lie) (hb5 : retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₅)
    (hb4 : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄) :
    action (AverageHolo.moveC U (aC S • retainedCriticalSolution d b)) =
      action U + pairForm1 (aC S) (retainedCriticalLiftOne hG U b) (current (aC S) hG U) +
        (1 / 2 : ℂ) * pairForm1 (aC S) (retainedCriticalLiftOne hG U b)
          ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
            dirichletDelta2pi hG Ω U (current (aC S) hG U)) (retainedCriticalLiftOne hG U b)) +
        ((1 / 2 : ℂ) * pairForm1 (aC S) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)))
            ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
              dirichletDelta2pi hG Ω U (current (aC S) hG U))
              (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)))) +
          retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
            (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) + retainedCriticalLiftOne hG U b)) := by
  have h1 := hConf.1 b hb hb5
  have hEq : retainedCriticalSolution d b = retainedCriticalSolutionOne d b := h1.1
  have hP : piF1 hG (S.ef ⁻¹' Ω) (retainedCriticalSolution d b) = retainedCriticalSolution d b := h1.2.1
  have hRD : RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω)
      (piF0 hG (S.ef ⁻¹' Ω) (Ds1L (aC S) U (piF1 hG (S.ef ⁻¹' Ω) (retainedCriticalSolution d b)))) = 0 := h1.2.2.2.1
  have hK : retainedFunctionalGauge hG Ω U (retainedCriticalSolutionOne d b) = 0 := by
    rw [hP, retainedFluctuation_RsD_piF0, hEq] at hRD
    exact hRD
  have hGJ := (hConf.2.2 hCrit).1
  obtain ⟨hA, hl, hs⟩ := fixedLift_small hG d b (fun c => G.lie_subset_lieC (hb c)) hb4
  have hC := action_fluctuation_chart hG d hFunc hCurrent hUnits hFine hLayer hWide hRM hCQ hQc hΔ₂ hGJ b hK hA hl
    (hs.trans d.argument_small.le)
  rw [hEq]
  exact hC

end

end CoreLean.WalkLocal
