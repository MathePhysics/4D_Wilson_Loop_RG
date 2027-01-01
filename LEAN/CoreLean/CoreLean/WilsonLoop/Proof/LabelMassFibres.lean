module

public import CoreLean.WilsonLoop.Proof.HistoryMajorants

/-!
# Label masses along the fibres of a map of terms

The masses in [WL] `prop:large-field-weight` are summed over all terms with a given label
(`eq:term-integral`).  An operation that sums histories, as in Core `eq:r-exponentiation`, maps
the terms of one expansion to those of another.  If the map keeps the label and each new mass is
the sum of the old masses over its fibre, then no label mass changes.

The fibres are those of a map on *all* terms of the expansion: every first-class choice and every
orientation is counted, with its own weight.

## Main definitions

* `DensityExpansion.groupByKey ϱ k l`: the terms of `ϱ` summed over the fibres of a key `k`, the
  sum over the fibre of `j` carrying the label `l j`.

## Main statements

* `DensityExpansion.toMeasure_groupByKey`: grouping by a key keeps the measure of the density.
* `DensityExpansion.sameLabelMasses_groupByKey`: it keeps the mass of every label if the label of
  a term is read from its key.
* `DensityExpansion.sameLabelMasses_of_fibres`: two expansions have the same label masses if a map
  of their terms keeps the labels and sums the masses over its fibres.

## Implementation notes

The key may be finer than the label, and it need not be surjective: a key without terms gives a
term of mass zero.  The fields of a grouped term are the disjoint union of the fields of its fibre
(`TermExpansion.regroup`).  It is a term of a `DensityExpansion` only, with no action or component
form of its own.

With `DensityExpansion.HasLargeFieldMassBound.of_sameLabelMasses` the bounds of
`prop:large-field-weight` pass from the summed expansion to the original one.

## References

[WL] `sec:identity`, `eq:term-integral`, `prop:large-field-weight`. Core `eq:r-exponentiation`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace CoreLean.WilsonLoop.DensityExpansion

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem}

section GroupByKey

variable (ϱ : DensityExpansion C G n) {κ : Type} [Countable κ] (k : ϱ.Index → κ)
  (l : κ → Label C n)

/-- **The terms of a density summed over the fibres of a key** `k`, with the labels `l` of the
keys.  For `k` the label itself these are the labelled terms of [WL] `sec:identity`; a finer key
keeps more of the history. -/
def groupByKey : DensityExpansion C G n where
  Index := κ
  term j := ⟨(ϱ.toTermExpansion.regroup k).term j, l j⟩

@[simp]
theorem groupByKey_Index : (ϱ.groupByKey k l).Index = κ :=
  rfl

/-- The label of a grouped term is the one assigned to its key. -/
@[simp]
theorem label_groupByKey (j : κ) : ((ϱ.groupByKey k l).term j).label = l j :=
  rfl

/-- The mass of a grouped term is the sum of the masses over the fibre of its key. -/
theorem mass_groupByKey (j : κ) :
    ((ϱ.groupByKey k l).term j).mass = ∑' i : {i // k i = j}, (ϱ.term i.1).mass :=
  ϱ.toTermExpansion.mass_regroup k j

/-- Grouping by a key keeps the measure of the density, whatever labels the keys carry. -/
@[simp]
theorem toMeasure_groupByKey : (ϱ.groupByKey k l).toMeasure = ϱ.toMeasure :=
  ϱ.toTermExpansion.toMeasure_regroup k

variable {k l}

/-- **Grouping by a key from which the label is read keeps the mass of every label** ([WL]
`eq:term-integral`): summing first over the fibres of the key and then over the keys with a given
label is summing over the terms with that label. -/
theorem sameLabelMasses_groupByKey (h : ∀ i, l (k i) = (ϱ.term i).label) :
    ϱ.SameLabelMasses (ϱ.groupByKey k l) := by
  intro ℓ
  have e := ϱ.toTermExpansion.tsum_mass_regroup_mul k (fun j ↦ l j = ℓ) (fun _ ↦ 1)
  simp only [mul_one] at e
  refine Eq.trans ?_ e.symm
  exact (Equiv.subtypeEquivRight (p := fun i : ϱ.Index ↦ (ϱ.term i).label = ℓ)
    (q := fun i : ϱ.Index ↦ l (k i) = ℓ) fun i ↦ by rw [h i]).tsum_eq
      fun i ↦ ϱ.toTermExpansion.mass i.1

end GroupByKey

/-- **Two expansions have the same label masses along a map of their terms** ([WL]
`eq:term-integral`) which keeps the labels (`hl`) and whose fibres sum to the masses of the target
(`hm`).  Both are assumed here; for one `𝐑`-operation `hm` is expected from Core
`eq:r-exponentiation`, where a new term is the sum over the first-class choices.  A term of the
target outside the range of `π` has mass zero by `hm`. -/
theorem sameLabelMasses_of_fibres {ϱ σ : DensityExpansion C G n} (π : ϱ.Index → σ.Index)
    (hl : ∀ i, (σ.term (π i)).label = (ϱ.term i).label)
    (hm : ∀ j, (σ.term j).mass = ∑' i : {i // π i = j}, (ϱ.term i.1).mass) :
    ϱ.SameLabelMasses σ := by
  intro ℓ
  refine (ϱ.sameLabelMasses_groupByKey (l := fun j ↦ (σ.term j).label) hl ℓ).trans ?_
  exact tsum_congr fun j ↦ (ϱ.mass_groupByKey π _ j.1).trans (hm j.1).symm

end CoreLean.WilsonLoop.DensityExpansion
