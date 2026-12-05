import CoreLean.Algebra
import CoreLean.WilsonLoop.ForMathlib.Topology.Polish
import CoreLean.WilsonLoop.ForMathlib.Topology.SecondCountable

/-!
# A compact gauge group is a Polish space

A gauge group is a subgroup of `GL(N, ℂ)`, so it is second countable
(`Subtype.instSecondCountableTopology`, `Units.instSecondCountableTopology`) and regular, hence
metrizable by Urysohn's theorem.  A compact gauge group is therefore Polish
(`PolishSpace.of_compactSpace`).  With it the gauge fields, the data of a sequence of domains and
the fields on a support form standard Borel spaces, on which the Borel graph theorem applies
(`CoreLean.WilsonLoop.measurable_axialMinimiser`).

## Main results

* `CoreLean.WilsonLoop.GaugeGroup.instPolishSpaceCarrier`: a compact gauge group is Polish.
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- A compact gauge group is a Polish space. -/
instance GaugeGroup.instPolishSpaceCarrier {G : GaugeGroup N} [CompactSpace G.carrier] :
    PolishSpace G.carrier :=
  PolishSpace.of_compactSpace _

end WilsonLoop

end CoreLean
