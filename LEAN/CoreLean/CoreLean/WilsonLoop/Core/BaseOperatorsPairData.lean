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

end CoreLean.WilsonLoop
