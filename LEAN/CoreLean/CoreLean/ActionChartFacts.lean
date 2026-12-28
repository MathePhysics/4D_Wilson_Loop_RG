module

public import CoreLean.RAF11a
public import CoreLean.RetainedCriticalSupportedUniform
public import CoreLean.RetainedNestedDirichlet

@[expose] public section

/-! # The chart of `prop:action-fluctuation` at a critical configuration, on a wide Dirichlet domain

The facts of `thm:critical` at one chart `d` on the Dirichlet domain `Ω` (`RetainedCriticalSupportedFacts`), at a
configuration which is critical for the sequence, on a wide domain.
* `ChartFacts`; `ChartFacts.crit_on`, `ChartFacts.wideDom`, `ChartFacts.inv`, `ChartFacts.cur`, `ChartFacts.fine`,
  `ChartFacts.layer`, `ChartFacts.covQ`, `ChartFacts.qlie`,
  `ChartFacts.symm`, `ChartFacts.fixedOne`, `ChartFacts.solution`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths WalkLocal BlockFormDirichlet PairConcrete CompressedInverse
open SequenceOperators ConcretePairing SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The facts of the chart `d` at a critical configuration `U`**, on the Dirichlet domain `Ω`. -/
structure ChartFacts {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {Ω : Set (Tor (ellT S.L S.mT))} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := S) hG U α₀ a₄ B_H C₆ Ω) (a₅ B₅ : ℝ) : Prop
    extends RetainedCriticalSupportedFacts d a₅ B₅ where
  crit : CriticalField S hG U
  wide : S.IsWide Ω
  size : 2 * S.L ≤ S.R * S.L ^ S.mM

namespace ChartFacts

variable {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
  {Ω : Set (Tor (ellT S.L S.mT))} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ} {d : RetainedCriticalSolutionData (S := S) hG U α₀ a₄ B_H C₆ Ω}
  (hd : ChartFacts d a₅ B₅)

include hd

theorem wideDom : WideDom S (S.ef ⁻¹' Ω) := retainedFluctuation_wideDom_of_isWide hd.wide

/-- `U` is critical on the Dirichlet domain. -/
theorem crit_on : SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) U) :=
  (retained_support_critical_iff S hG (S.ef ⁻¹' Ω)
    (fun x y hy hx => retained_nested_wide_margin Ω hd.wide y hy (S.ef x) hx) hd.size U).mp hd.crit

theorem inv : RetainedPropagatorInvertible hG Ω U := hd.algebra.units

theorem cur : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U) := hd.algebra.currentClauses

theorem fine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))) :=
  hd.algebra.fine

theorem layer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
    (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U (current (aC S) hG U)) (ΩD := Ω))) :=
  hd.algebra.layer

theorem covQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0 :=
  hd.algebra.covQ

theorem qlie : ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG (S.ef ⁻¹' Ω) A = A →
    ∀ c : retainedLayerBonds S Ω, Qseq S (fun _ => True) (fun W : GLN => LogM (W : Mat)) U A c.val ∈ G.lieC :=
  hd.average

theorem symm (A C : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (dirichletDelta2 hG Ω U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG Ω U (current (aC S) hG U) C) :=
  hd.algebra.secondSymm A C

theorem fixedOne : RetainedFixedOneAnalytic d := hd.one

/-- The critical solution at real layer data is a real form of the Dirichlet domain. -/
theorem solution {b : retainedLayerBonds S Ω → Mat} (hb : ∀ c, b c ∈ G.lie)
    (hb5 : retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₅) :
    piF1 hG (S.ef ⁻¹' Ω) (retainedCriticalSolution d b) = retainedCriticalSolution d b ∧
      ∀ μ x, retainedCriticalSolution d b μ x ∈ G.lie :=
  let h := hd.conf.1 b hb hb5
  ⟨h.2.1, h.2.2.1⟩

end ChartFacts

end

end RetainedUnit
end CoreLean
