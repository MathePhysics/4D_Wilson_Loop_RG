module

public import CoreLean.RetainedContinuationIndependence
public import CoreLean.WilsonLoop.Core.BaseOperators

/-!
# The operators at a base and their independence of the continuation

`lem:continuation-independence` of the Core compares the operators of a Dirichlet domain at two
continuations.  Its hypotheses are the existence of the operators at both pairs, upstream's
`RetainedContinuationPairData`; they hold at a pair with `HasBaseOperators`.

## Main statements

* `CoreLean.WilsonLoop.HasBaseOperators.continuationPairData`.
* `CoreLean.WilsonLoop.HasBaseOperators.analyticAt_dirichletH1`: the lift `H₁` is holomorphic in the pair.

## References

* Core `lem:continuation-independence`, `lem:base-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom WalkLocal SFBounds SequenceAverages SequenceIndex
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ} {C : BaseConstants N L}
  {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {X J : Form1 N (SequenceAverages.N0 S)} {α₁ β γ : ℝ}

/-- **The operators at a base exist in the sense of `lem:continuation-independence`.** -/
theorem HasBaseOperators.continuationPairData (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) :
    RetainedContinuationPairData hG ΩD
      (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J := by
  obtain ⟨⟨hU, hπ, h₁, hc, -⟩, ⟨b₀, bπ, b₁, bc, -⟩, -⟩ := h.pair
  obtain ⟨α₀, a, hchart⟩ := h.chart
  exact ⟨⟨hU, hπ, hc, b₀.unit, bπ.unit, bc.unit, hchart.scalarAverage, hchart.vectorAverage⟩, h₁,
    b₁.unit⟩

/-- **The lift `H₁` at a base is holomorphic in the pair** (Core, `prop:pair-operators`(i)). -/
theorem HasBaseOperators.analyticAt_dirichletH1 (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (ν : BlockFormDirichlet.retainedLayerBonds S ΩD → Matrix (Fin N) (Fin N) ℂ) :
    AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ↦
      dirichletH1 hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) q.1)) q.2
        (BlockFormDirichlet.extendLayerData S ν)) (X, J) :=
  (h.pair.1.2.2.2.2.2.1 ν).2.1

end CoreLean.WilsonLoop
