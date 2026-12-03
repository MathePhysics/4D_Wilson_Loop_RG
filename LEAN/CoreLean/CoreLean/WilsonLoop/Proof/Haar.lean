import CoreLean.WilsonLoop.Sanity.Measure

/-!
# The Haar measure of the gauge group and of the gauge fields

The lattice theory of [WL] `eq:lattice-measure` is built on the product `dU` of the normalised
Haar measures of the compact gauge group over the positive bonds.  This file collects what the
later files use about these measures.

## Main results

* `MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_isProbabilityMeasure`,
  `MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_isProbabilityMeasure`: a Haar
  probability measure, which exists on a compact group only, is invariant under right
  translations and under inversion.
* `CoreLean.WilsonLoop.haar`, `CoreLean.WilsonLoop.haarField` are probability measures, and the
  former is invariant under left and right translations and under inversion.

## Implementation notes

* `GL(N, ℂ)` has a countable basis; the instance is not found by unification through `Matrix`
  and is stated here.
-/

open MeasureTheory

namespace MeasureTheory.Measure.IsHaarMeasure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ]

/-- A Haar probability measure is invariant under right translations. -/
theorem isMulRightInvariant_of_isProbabilityMeasure : μ.IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  have : IsProbabilityMeasure (Measure.map (· * g) μ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).2 inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- A Haar probability measure is invariant under inversion. -/
theorem isInvInvariant_of_isProbabilityMeasure : μ.IsInvInvariant := by
  have := isMulRightInvariant_of_isProbabilityMeasure μ
  have hinv : IsProbabilityMeasure μ.inv := by
    rw [Measure.inv]
    exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance
  have hHaar : μ.inv.IsHaarMeasure := { }
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

end MeasureTheory.Measure.IsHaarMeasure

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

instance : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))

instance : SecondCountableTopology GLN :=
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

instance (G : GaugeGroup N) : SecondCountableTopology G.carrier :=
  TopologicalSpace.Subtype.secondCountableTopology (G.carrier : Set GLN)

variable (G : GaugeGroup N) [CompactSpace G.carrier]

instance : (haar G).IsHaarMeasure := inferInstanceAs (Measure.haarMeasure ⊤).IsHaarMeasure

instance : IsProbabilityMeasure (haar G) := isProbabilityMeasure_haar G

instance : (haar G).IsMulRightInvariant :=
  Measure.IsHaarMeasure.isMulRightInvariant_of_isProbabilityMeasure _

instance : (haar G).IsInvInvariant :=
  Measure.IsHaarMeasure.isInvInvariant_of_isProbabilityMeasure _

instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (haarField G n) :=
  isProbabilityMeasure_haarField G n

end WilsonLoop

end CoreLean
