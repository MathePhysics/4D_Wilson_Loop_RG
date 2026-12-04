import CoreLean.WilsonLoop.ForMathlib.Basic.Rel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The Borel graph theorem

A map between standard Borel spaces is measurable if and only if its graph is a measurable
subset of the product. This is the measurable counterpart of the closed graph theorem
`continuous_iff_isClosed_graph` for maps into a compact Hausdorff space.

## Main results

* `Measurable.measurableSet_graph`: the graph of a measurable map into a space with measurable
  diagonal is measurable.
* `measurable_of_measurableSet_graph`: a map between standard Borel spaces whose graph is
  measurable is measurable. The preimage of a measurable set `s` is the image under `Prod.fst`,
  injective on the graph, of the measurable set `f.graph ∩ univ ×ˢ s`; it is measurable by the
  Lusin–Souslin theorem `MeasurableSet.image_of_measurable_injOn`.
* `measurable_iff_measurableSet_graph`: the equivalence.

## Implementation notes

These are Mathlib candidates, for `Mathlib/MeasureTheory/Constructions/Polish/Basic.lean`, next to
the Lusin–Souslin theorem. Mathlib has the special case `measurableSet_graph` of the first
statement for real-valued maps (in `Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean`, with the
graph written `{p | p.2 = f p.1}`).

## References

* [A. S. Kechris, *Classical descriptive set theory*][kechris1995], Theorem 14.12.

In the project the theorem gives the measurability of a unique minimiser,
`SetRel.measurable_of_mem_fiberArgmin`.
-/

open Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}

/-- The graph of a measurable map into a space with measurable diagonal is measurable. -/
theorem Measurable.measurableSet_graph [MeasurableEq Y] (hf : Measurable f) :
    MeasurableSet f.graph :=
  measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd

/-- **The Borel graph theorem.** A map from a standard Borel space to a standard Borel space whose
graph is measurable is measurable. -/
theorem measurable_of_measurableSet_graph [StandardBorelSpace X] [StandardBorelSpace Y]
    (hf : MeasurableSet f.graph) : Measurable f := by
  intro s hs
  rw [Set.preimage_eq, SetRel.preimage_eq_image_fst]
  refine (hf.inter (MeasurableSet.univ.prod hs)).image_of_measurable_injOn measurable_fst ?_
  rintro ⟨x, y⟩ ⟨hxy, -⟩ ⟨x', y'⟩ ⟨hxy', -⟩ (rfl : x = x')
  exact Prod.ext rfl ((hxy : f x = y).symm.trans hxy')

/-- **The Borel graph theorem.** A map between standard Borel spaces is measurable if and only if
its graph is measurable. -/
theorem measurable_iff_measurableSet_graph [StandardBorelSpace X] [StandardBorelSpace Y] :
    Measurable f ↔ MeasurableSet f.graph :=
  ⟨Measurable.measurableSet_graph, measurable_of_measurableSet_graph⟩
