module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Compact metrizable spaces are Polish; the units of a metrizable monoid are metrizable

A compact metrizable space is complete for every compatible metric and second countable, hence
Polish.  The units `Mˣ` of a metrizable topological monoid, with the topology of the embedding
`u ↦ (u, u⁻¹)` into `M × Mᵐᵒᵖ`, are metrizable.  Together they make a compact subgroup of
`GL(N, ℂ) = (Matrix (Fin N) (Fin N) ℂ)ˣ`, such as a compact gauge group, a Polish space, and so the
gauge fields with values in it a standard Borel space, on which the Borel graph theorem
(`CoreLean.WilsonLoop.ForMathlib.MeasureTheory.BorelGraph`) applies.

## Main results

* `PolishSpace.of_compactSpace`: a compact metrizable space is Polish.
* `Units.instMetrizableSpace`: the units of a metrizable topological monoid are metrizable.

## Implementation notes

These are Mathlib candidates: the first for `Mathlib/Topology/MetricSpace/Polish.lean`, the second
for `Mathlib/Topology/Algebra/Constructions.lean`.  `PolishSpace.of_compactSpace` is not an
instance, since `PolishSpace` itself provides metrizability.
-/

@[expose] public section

open TopologicalSpace

/-- A compact metrizable space is Polish. -/
theorem PolishSpace.of_compactSpace (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] : PolishSpace X :=
  let := metrizableSpaceMetric X
  inferInstance

namespace Units

variable {M : Type*} [TopologicalSpace M] [Monoid M]

/-- The units of a metrizable topological monoid, with the topology of the embedding
`u ↦ (u, u⁻¹)`, form a metrizable space. -/
instance instMetrizableSpace [MetrizableSpace M] : MetrizableSpace Mˣ :=
  have : MetrizableSpace Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.metrizableSpace
  isEmbedding_embedProduct.metrizableSpace

end Units
