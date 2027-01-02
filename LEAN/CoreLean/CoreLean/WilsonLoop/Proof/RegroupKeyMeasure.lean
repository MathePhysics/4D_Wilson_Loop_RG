module

public import CoreLean.WilsonLoop.Core.TermRegroup
public import CoreLean.WilsonLoop.Proof.SummedLoopVersion

/-!
# The measure of a regrouped insertion at one key

An expansion can be summed over the terms with a given key in two ways. Regrouping gives one term
per key, on the disjoint union of the fields of those terms (`TermExpansion.regroup`), and a family
of observables becomes one insertion in it (`TermExpansion.regroupInsertion`). The measure of a key
(`TermExpansion.keyMeasure`) is the sum of the images of the weighted terms under the observables.
This file identifies the image of the first under the insertion with the second.

## Main statements

* `TermExpansion.map_regroupInsertion_weighted_eq_keyMeasure`: the image of the weighted measure
  of the regrouped term at a key is the measure of that key.
* `TermExpansion.map_regroupInsertion_smul_weighted_eq_smul_keyMeasure`: the same after scaling
  the weighted measure by a constant in `ℝ≥0∞`.

## Implementation notes

The keys are countable, as `TermExpansion.regroup` requires. No mass is assumed finite, and a key
without terms gives the zero measure on both sides. The statements are not `simp` lemmas, since a
regrouped term can also be expanded into its summands.

## References

[WL] `sec:identity`, `eq:term-integral`, `eq:term-expectation`; Supplement
`prop:ensemble-operation`(ii), `def:matched-terms`. The statements compare two descriptions of the
measure of the terms with a given label. They contain no estimate of these sources.
-/

public section

open MeasureTheory

open scoped ENNReal

namespace CoreLean.WilsonLoop.TermExpansion

universe u v

variable {V : Type v} [MeasurableSpace V] {κ Ω : Type*} [Countable κ] [MeasurableSpace Ω]
  {𝔈 : TermExpansion.{u, v, u} V} {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω}

/-- **The law of the observables on a regrouped term is the measure of its key**: the image of the
weighted measure of the sum of the terms with key `j` is the sum of the images of their weighted
measures ([WL] `sec:identity`, `eq:term-integral`). -/
theorem map_regroupInsertion_weighted_eq_keyMeasure (hobs : ∀ i, Measurable (obs i)) (j : κ) :
    ((𝔈.regroup k).term j).weighted.map (𝔈.regroupInsertion k obs j) = 𝔈.keyMeasure k obs j := by
  change (ExpansionTerm.sigma fun i : {i // k i = j} ↦ 𝔈.term i).weighted.map
    (𝔈.regroupInsertion k obs j) = _
  rw [ExpansionTerm.weighted_sigma]
  exact Measure.map_sigma _ (𝔈.measurable_regroupInsertion k hobs j)

/-- The law of the observables on a regrouped term whose weighted measure is scaled by `c` is `c`
times the measure of its key. The constant may be `0` or `∞`. For a positive term of finite nonzero
mass, the inverse of the mass gives the normalisation of [WL] `eq:term-expectation`. -/
theorem map_regroupInsertion_smul_weighted_eq_smul_keyMeasure (hobs : ∀ i, Measurable (obs i))
    (c : ℝ≥0∞) (j : κ) :
    (c • ((𝔈.regroup k).term j).weighted).map (𝔈.regroupInsertion k obs j) =
      c • 𝔈.keyMeasure k obs j := by
  rw [Measure.map_smul c (𝔈.measurable_regroupInsertion k hobs j).aemeasurable,
    map_regroupInsertion_weighted_eq_keyMeasure hobs]

end CoreLean.WilsonLoop.TermExpansion
