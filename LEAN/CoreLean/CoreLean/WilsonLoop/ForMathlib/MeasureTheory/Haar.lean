module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Haar measures on compact groups are bi-invariant and inversion invariant

A Haar measure `μ` is left invariant by definition.  On a compact group it is also right
invariant and invariant under inversion.  The image of `μ` under a right translation is again
left invariant; once `μ` is known to be right invariant, its image under inversion is left
invariant too.  Both images are finite measures with the total mass of `μ`, and on a compact
group such a measure is `μ` (by `isMulInvariant_eq_smul_of_compactSpace`).  A finite Haar
measure lives on a compact group, so the same holds for finite (e.g. probability) Haar measures.

In the lattice gauge theory of [WL] these facts are used for the product `dU` of the
normalised Haar measures of the gauge group (`eq:lattice-measure`), in particular for its
invariance under the symmetries of the lattice (`lem:lattice-invariance`).

## Main results

* `MeasureTheory.Measure.isMulInvariant_eq_of_measure_univ_eq`: on a compact group, a
  left-invariant measure with the (finite) total mass of a Haar measure `μ` is `μ`.
* `MeasureTheory.Measure.compactSpace_of_isMulLeftInvariant`: a group carrying a finite
  left-invariant measure which is positive on open sets is compact (if weakly locally compact).
* `MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace`,
  `MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_compactSpace` (instances): a Haar
  measure on a compact group is right invariant and inversion invariant.
* `MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_isFiniteMeasure`,
  `MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_isFiniteMeasure`: the same for a
  finite Haar measure on a weakly locally compact group.

All results have additive versions.

## Implementation notes

These are Mathlib candidates (for `Mathlib/MeasureTheory/Measure/Haar/Unique.lean`).  Upstream's
`LEAN/Libraries/PeterWeyl/PeterWeyl/Basic.lean` has the two compact-group instances, with the
same short names in the namespace `PeterWeyl` (`PeterWeyl.isMulRightInvariant_of_compactSpace`,
`PeterWeyl.isInvInvariant_of_compactSpace`), proved through the modular character, for another
Mathlib version; that library is not a dependency of `CoreLean`.  The proofs here use only the
uniqueness of Haar measure on compact groups.  Upstream's module `CoreLean.HaarCompact`, which had
a copy of PeterWeyl's two instances, now only imports this file.
-/

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- **Uniqueness of Haar measure on a compact group, normalised by the total mass.** On a compact
group, a left-invariant measure which gives the group the same mass as a Haar measure `μ` is
`μ`. -/
@[to_additive /-- **Uniqueness of additive Haar measure on a compact group, normalised by the
total mass.** On a compact additive group, a left-invariant measure which gives the group the
same mass as an additive Haar measure `μ` is `μ`. -/]
theorem isMulInvariant_eq_of_measure_univ_eq [CompactSpace G] (μ' μ : Measure G)
    [IsHaarMeasure μ] [IsMulLeftInvariant μ'] (h : μ' univ = μ univ) : μ' = μ := by
  have : IsFiniteMeasure μ' := ⟨h ▸ measure_lt_top μ univ⟩
  obtain ⟨c, hμ⟩ : ∃ c : NNReal, μ' = c • μ := ⟨_, isMulInvariant_eq_smul_of_compactSpace μ' μ⟩
  have hc : (c : ℝ≥0∞) * μ univ = 1 * μ univ :=
    calc (c : ℝ≥0∞) * μ univ = (c • μ) univ := by rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
      _ = 1 * μ univ := by rw [← hμ, h, one_mul]
  rw [ENNReal.mul_left_inj (IsOpenPosMeasure.open_pos _ isOpen_univ univ_nonempty)
    (measure_ne_top μ univ), ENNReal.coe_eq_one] at hc
  rw [hμ, hc, one_smul]

/-- A weakly locally compact group which carries a finite left-invariant measure, positive on
open sets (e.g. a finite Haar measure), is compact. -/
@[to_additive /-- A weakly locally compact additive group which carries a finite left-invariant
measure, positive on open sets (e.g. a finite additive Haar measure), is compact. -/]
theorem compactSpace_of_isMulLeftInvariant [WeaklyLocallyCompactSpace G] (μ : Measure G)
    [IsOpenPosMeasure μ] [IsMulLeftInvariant μ] [IsFiniteMeasure μ] : CompactSpace G := by
  by_contra H
  rw [not_compactSpace_iff] at H
  exact measure_ne_top μ univ (measure_univ_of_isMulLeftInvariant μ)

namespace IsHaarMeasure

variable (μ : Measure G) [IsHaarMeasure μ]

/-- A Haar measure on a compact group is right invariant. -/
@[to_additive /-- An additive Haar measure on a compact additive group is invariant under
right translations. -/]
instance (priority := 100) isMulRightInvariant_of_compactSpace [CompactSpace G] :
    IsMulRightInvariant μ :=
  ⟨fun g ↦ isMulInvariant_eq_of_measure_univ_eq _ _ <| by
    rw [map_apply (measurable_mul_const g) .univ, preimage_univ]⟩

/-- A Haar measure on a compact group is invariant under inversion. -/
@[to_additive /-- An additive Haar measure on a compact additive group is invariant under
negation. -/]
instance (priority := 100) isInvInvariant_of_compactSpace [CompactSpace G] :
    IsInvInvariant μ :=
  ⟨isMulInvariant_eq_of_measure_univ_eq _ _ <| by rw [inv_apply, inv_univ]⟩

/-- A finite Haar measure (e.g. a Haar probability measure) is right invariant. -/
@[to_additive /-- A finite additive Haar measure is invariant under right translations. -/]
theorem isMulRightInvariant_of_isFiniteMeasure [WeaklyLocallyCompactSpace G]
    [IsFiniteMeasure μ] : IsMulRightInvariant μ :=
  have := compactSpace_of_isMulLeftInvariant μ
  inferInstance

/-- A finite Haar measure (e.g. a Haar probability measure) is invariant under inversion. -/
@[to_additive /-- A finite additive Haar measure is invariant under negation. -/]
theorem isInvInvariant_of_isFiniteMeasure [WeaklyLocallyCompactSpace G] [IsFiniteMeasure μ] :
    IsInvInvariant μ :=
  have := compactSpace_of_isMulLeftInvariant μ
  inferInstance

end IsHaarMeasure

end MeasureTheory.Measure
