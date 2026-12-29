module

public import CoreLean.Algebra
public import CoreLean.WilsonLoop.ForMathlib.Topology.Polish
public import CoreLean.WilsonLoop.ForMathlib.Topology.SecondCountable

/-!
# A compact gauge group is a Polish space

A gauge group is a subgroup of `GL(N, ℂ)`, so it is second countable
(`Subtype.instSecondCountableTopology`, `Units.instSecondCountableTopology`) and regular, hence
metrizable by Urysohn's theorem.  A compact gauge group is therefore Polish
(`PolishSpace.of_compactSpace`).  With it the gauge fields, the data of a sequence of domains and
the fields on a support form standard Borel spaces, on which the Borel graph theorem applies
(`CoreLean.WilsonLoop.measurable_axialMinimiser`), and the images of injective continuous maps of
Borel sets of gauge fields are Borel (`CoreLean.WilsonLoop.IsAdaptedChart.measurableSet_image`).

## Main results

* `CoreLean.GaugeGroup.instPolishSpaceCarrier`: a compact gauge group is Polish.
-/

@[expose] public section

namespace CoreLean

namespace GaugeGroup

variable {N : ℕ}

/-- A compact gauge group is a Polish space. -/
instance instPolishSpaceCarrier {G : GaugeGroup N} [CompactSpace G.carrier] :
    PolishSpace G.carrier :=
  PolishSpace.of_compactSpace _

end GaugeGroup

end CoreLean
