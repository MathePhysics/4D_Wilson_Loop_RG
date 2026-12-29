module

public import CoreLean.WilsonLoop.ForMathlib.Basic.Rel
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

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
* `measurable_of_unique_mem_measurableSet`: a map which picks, over a measurable set of parameters,
  the unique point of the section of a measurable relation, and is constant elsewhere, is
  measurable (a selection without a selection theorem).

## Implementation notes

These are Mathlib candidates, for `Mathlib/MeasureTheory/Constructions/Polish/Basic.lean`, next to
the Lusin–Souslin theorem. Mathlib has the special case `measurableSet_graph` of the first
statement for real-valued maps (in `Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean`, with the
graph written `{p | p.2 = f p.1}`).

## References

* [A. S. Kechris, *Classical descriptive set theory*][kechris1995], Theorem 14.12.

In the project the theorem gives the measurability of a unique minimiser,
`SetRel.measurable_of_mem_fiberArgmin`, and of the minimiser in the axial gauge of the Balaban
Core (`CoreLean.WilsonLoop.measurable_axialMinimiser`).
-/

@[expose] public section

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

/-- **Measurability of a unique selection.**  Let `Γ ⊆ X × Y` and `E ⊆ X` be measurable, `X`, `Y`
standard Borel.  If over every `x ∈ E` the section of `Γ` is the single point `f x`, and `f` is a
constant `y₀` off `E`, then `f` is measurable: its graph is `(Γ ∩ E × Y) ∪ (Eᶜ × {y₀})`.  The
topological twin, for `Y` compact and `Γ` closed, is `continuousOn_of_unique_mem_isClosed`
(`ForMathlib/Topology/ClosedGraph.lean`). -/
theorem measurable_of_unique_mem_measurableSet [StandardBorelSpace X] [StandardBorelSpace Y]
    {Γ : Set (X × Y)} (hΓ : MeasurableSet Γ) {E : Set X} (hE : MeasurableSet E) {y₀ : Y}
    (hf : ∀ x ∈ E, (x, f x) ∈ Γ) (huniq : ∀ x ∈ E, ∀ y, (x, y) ∈ Γ → y = f x)
    (hf₀ : ∀ x ∉ E, f x = y₀) : Measurable f := by
  refine measurable_of_measurableSet_graph ?_
  have h : f.graph = (Γ ∩ E ×ˢ univ) ∪ Eᶜ ×ˢ {y₀} := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ E
    · simp only [Function.mem_graph, mem_union, mem_inter_iff, mem_prod, hx, mem_univ, and_true,
        mem_compl_iff, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ h ▸ hf x hx, fun h ↦ (huniq x hx y h).symm⟩
    · simp only [Function.mem_graph, mem_union, mem_inter_iff, mem_prod, hx, false_and,
        and_false, false_or, mem_compl_iff, not_false_eq_true, true_and, mem_singleton_iff,
        hf₀ x hx]
      exact eq_comm
  rw [h]
  exact (hΓ.inter (hE.prod MeasurableSet.univ)).union (hE.compl.prod (measurableSet_singleton y₀))
