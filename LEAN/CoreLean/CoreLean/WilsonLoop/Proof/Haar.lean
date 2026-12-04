import CoreLean.WilsonLoop.Sanity.Measure
import CoreLean.WilsonLoop.Lattice.GField
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar
import CoreLean.WilsonLoop.ForMathlib.Topology.SecondCountable

/-!
# The Haar measure of the gauge group and of the gauge fields

The lattice theory of [WL] `eq:lattice-measure` is built on the product `dU` of the normalised
Haar measures of the compact gauge group over the positive bonds.  This file records the
instances which the later files use about these measures.

## Main results

* `CoreLean.WilsonLoop.haar`, `CoreLean.WilsonLoop.haarField` are probability measures, and the
  former is a Haar measure; it is then invariant under right translations and under inversion
  by `MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace` and
  `MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_compactSpace`.
* `CoreLean.WilsonLoop.measurePreserving_smul`: the measure `dU` is invariant under the gauge
  transformations (also the instance `SMulInvariantMeasure`).
* The gauge group has a countable basis (from `Subtype.instSecondCountableTopology`,
  `Units.instSecondCountableTopology` and `Matrix.instSecondCountableTopology`).
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]

instance : (haar G).IsHaarMeasure := inferInstanceAs (Measure.haarMeasure ⊤).IsHaarMeasure

instance : IsProbabilityMeasure (haar G) := isProbabilityMeasure_haar G

instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (haarField G n) :=
  isProbabilityMeasure_haarField G n

/-! ### Gauge invariance of `dU` -/

variable {G} {n : ℕ} [NeZero n]

/-- A gauge transformation preserves the measure `dU`: on each positive bond `b` it is the map
`g ↦ u(b₋) g u(b₊)⁻¹`, which preserves the Haar measure of the compact group. -/
theorem measurePreserving_smul (u : GaugeTransform G.carrier n) :
    MeasurePreserving (u • · : GField G n → GField G n) (haarField G n) (haarField G n) :=
  measurePreserving_pi _ _ fun _ ↦ measurePreserving_pi _ _ fun _ ↦
    (measurePreserving_mul_right (haar G) _).comp (measurePreserving_mul_left (haar G) _)

/-- The measure `dU` is gauge invariant. -/
instance instSMulInvariantMeasureHaarField :
    SMulInvariantMeasure (GaugeTransform G.carrier n) (GField G n) (haarField G n) :=
  ⟨fun u _ hs ↦ (measurePreserving_smul u).measure_preimage hs.nullMeasurableSet⟩

end WilsonLoop

end CoreLean
