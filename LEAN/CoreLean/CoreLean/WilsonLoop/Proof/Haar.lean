module

public import CoreLean.WilsonLoop.Sanity.Measure
public import CoreLean.WilsonLoop.Lattice.GField
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar
public import CoreLean.WilsonLoop.ForMathlib.Topology.SecondCountable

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
* `CoreLean.WilsonLoop.measurePreserving_smul_bonds`: so is the product of the Haar measures over a
  set `B` of bonds, under the gauge action on the values on `B` (also the instance
  `SMulInvariantMeasure`); the field off `B` being fixed, this is the invariance of the Haar
  measures under `V ↦ V^u` in the proof of Core `thm:step-identity`.
* `CoreLean.WilsonLoop.GField.measurable_gauge`: the gauge transform `V^u` is a Borel function of
  `(u, V)`.
* The gauge group has a countable basis (from `Subtype.instSecondCountableTopology`,
  `Units.instSecondCountableTopology` and `Matrix.instSecondCountableTopology`), so that the gauge
  fields form a Borel space (`CoreLean.WilsonLoop.GField.instBorelSpace`): continuous functions of
  several gauge fields are measurable.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The gauge fields form a Borel space: a countable product of second countable Borel spaces
(the pattern of `CoreLean.WilsonLoop.Data.instBorelSpace`). -/
instance GField.instBorelSpace {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero n] :
    BorelSpace (GField G n) :=
  Pi.borelSpace

variable {N : ℕ}

/-- **The gauge transform of a gauge field is a Borel function of the transformation and the
field** (the instance `GaugeTransform.instMeasurableSMul₂Field`). -/
theorem GField.measurable_gauge {G : GaugeGroup N} {n : ℕ} :
    Measurable fun p : (Site n → G.carrier) × GField G n ↦ p.2.gauge p.1 :=
  measurable_smul.comp ((GaugeTransform.measurable_ofFun.comp measurable_fst).prodMk measurable_snd)

variable (G : GaugeGroup N) [CompactSpace G.carrier]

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

section Bonds

variable {m : ℕ} (B : Finset (Fin 4 × Site m))

/-- **A gauge transformation preserves the product of the Haar measures over a set `B` of
bonds**, acting on the values on `B`: on each bond `b` the map `v(b) ↦ u(b₋) v(b) u(b₊)⁻¹` is a
left and a right translation. -/
theorem measurePreserving_smul_bonds (u : GaugeTransform G.carrier m) :
    MeasurePreserving (u • · : (B → G.carrier) → B → G.carrier) (Measure.pi fun _ ↦ haar G)
      (Measure.pi fun _ ↦ haar G) :=
  measurePreserving_pi (fun _ : B ↦ haar G) (fun _ ↦ haar G) fun b ↦
    (measurePreserving_mul_right (haar G) (u (b.1.2 + unit m b.1.1))⁻¹).comp
      (measurePreserving_mul_left (haar G) (u b.1.2))

/-- The product of the Haar measures over a set of bonds is gauge invariant. -/
instance instSMulInvariantMeasureBonds :
    SMulInvariantMeasure (GaugeTransform G.carrier m) (B → G.carrier)
      (Measure.pi fun _ ↦ haar G) :=
  ⟨fun u _ hs ↦ (measurePreserving_smul_bonds B u).measure_preimage hs.nullMeasurableSet⟩

end Bonds

end WilsonLoop

end CoreLean
