module

public import CoreLean.RAF27
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The action expansion at the critical solution in the form of `g(𝔟)`

`prop:action-fluctuation`(b) at a fixed chart, for a `𝔤`-valued constraint field `𝔟` in the chart, without a minimal
configuration: `A(e^{ia₀ℋ(𝔟)}U) = A(U) + ⟨H₁𝔟, 𝐉⟩ + ½⟨H₁𝔟, ΓH₁𝔟⟩ + 𝖶(𝔟)` (`action_fluctuation_at` with the
definitions of `linPart`, `quadPart`, `Wfun`, `GammaOp`). This is the input `hAF` of `EgF_eq` at the `𝔤`-valued `A`.
* `action_gfun_at`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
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
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **`A(e^{ia₀ℋ(𝔟)}U) = A(U) + g(𝔟)`** for a `𝔤`-valued `𝔟` in the chart. -/
theorem action_gfun_at (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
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
      action U + (linPart hG U b + quadPart hG U b + Wfun hG d b) := by
  have hB := action_fluctuation_at hG d hConf hCrit hFunc hCurrent hUnits hFine hLayer hWide hRM hCQ hQc hΔ₂ b hb hb5 hb4
  rw [hB, linPart_apply, quadPart, Wfun, GammaOp]
  ring

end

end RetainedUnit
end CoreLean
